# S128 evidence delta

> **Owner:** `qa`. **Readers:** `test`, for the one dispatch of §6; `dev`, for
> the module evidence of §7 and the edits of §8; `sprint`, for the readiness
> position of §10 and the handoffs of §11; `arch` and `design`, for the leads
> of §9, §13 and §14; the user, for the residuals of §10.3.
> **Authority:** the [S128 sprint plan](../../sprints/archive/sprint-128.md), Scope and
> Notes; spec [§10.10](../../spec/10-io.md#1010-platform-abi-contract) and
> [§12.8](../../spec/12-runtime.md#128-platform-abi) as ruled under S128-Q1
> and S128-Q2; the [platform contract](../../design/arch/platform-interface.md)
> §5.5.6 to §5.8, §6.4 and §6.6; rows TB-1, HR-1 and VA-1 with TB-1a, TB-1b,
> HR-1a to HR-1d, TT-1 and TP-1, as
> the [row record](../../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124)
> lists them and the [architecture review](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md)
> states them (§3 to §5, §9 to §12); [platform design](../../design/platform/platform.md)
> §4.3, §4.5 to §4.7 and §6.1; the host designs:
> [platform host](../../design/intrinsics/platform-host.md),
> [platform releases](../../design/backend/platform-releases.md),
> [io integration](../../design/int/io-integration.md) §2.3 to §2.11,
> [ownership and disposal](../../design/intrinsics/ownership-and-disposal.md)
> §2.1 and [primitives](../../design/primitives/primitives.md) §2.4; the
> [platform audit](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/audits/cranelisp-platform-s127.md),
> R1 to R4; ACT-0993 (its completion evidence is met, §17.5);
> the [S127 attribution](s127-evidence-delta.md#1967-audit-leads-r1-and-r2-reproduced-attribution)
> and [baseline run](s127-evidence-delta.md#1973-the-run-before-the-commits).
> **Checkpoint:** `main` at `7f59af95`, 2026-12-11. `src/`, `crates/`,
> `tests/`, `platforms/` and `exemplar/` equal that commit. No suite was run:
> the baseline is the S127 run on this source. `qa` probed the existing debug
> binary and platform libraries (built 2026-12-10 and 2026-12-11, not rebuilt)
> in scratch directories (§9, §12, §13). Each probe figure is a single-shot reading
> unless a count is given. Everything else was read from the files named.
> The specification and the designs are read as they stand in the working
> tree after Phase 5 Wave 0; the platform contract states ABI 13 and lists
> its differences from this source in its §2.3.

This is the settled delta for one `test` dispatch. Conditions continue the
S127 numbering. Each condition carries its class: **acceptance**, **safety
fence**, **diagnostic observer** or **maintenance**.

## 1. Opening state

The baseline is 9,826 run, 22 failed. Five of the 22 are attributed to the
focus module and are this sprint's to turn green. The other 17 are carried
on their tests and are outside the scope.

| Module | Reds | Grade | S128 |
|---|---|---|---|
| `cranelisp-platform`: a field-less variant across the boundary | 3 | A: a crash | fixed by row TB-1 |
| `cranelisp-platform` and the host: a parent's heap children leak | 2 | B: the memory rule is not met on this path, and an author has no workaround | fixed by row HR-1 |
| `cranelisp-typecheck` | 12 | as carried | excluded |
| `src/` and backend carries | 5 | as carried | excluded |

Two faults have no failing test today. Both are graded A.

- **The linked executable makes no version check** (review §1.3), on `arch`'s
  source reading: a platform archive of another layout is initialised and
  run. Cell 18 reproduces it.
- **A layout-hash refusal ends in a fault when a cached module is loaded**
  (§13), reproduced by `qa`. It is attributed to `src/`, outside the focus
  module, and the user added its correction to the scope. Cell 22 reproduces
  it.

## 2. Risks, most harmful first

| # | Risk | Harm | Condition |
|---|---|---|---|
| 1 | A platform of another layout is entered before it is refused | The host and the platform exchange structs of different sizes: memory corruption with no report | 58 |
| 2 | The linked start checks a stamp that is not the linked archive's | The refusal can never fire in a linked executable, and every test of a good platform still passes | 58 |
| 3 | A release reaches a block the host has no release for, or the wrong one | The process ends on a valid program, or a child is freed twice | 57 |
| 4 | A tag is counted or read as a block somewhere the three carried cells do not reach | A wild atomic write | 56 |
| 5 | The release key's text differs between the platform and the host for an applied type | Every platform that takes an instantiation of a parametric type ends the process at its first release | 57 |
| 6 | A release runs before the host has registered it, or after the code it enters is unmapped | The process ends on a valid program, or a release enters unmapped code | 57 |
| 7 | A refused platform leaves its table in the session | A later reader of that table reads unmapped memory; the refusal is never reported | §13 |
| 8 | A check retained from an earlier sprint keeps passing while saying nothing | Each ABI step updates copies that detect no fault; a reader takes them for evidence | §8 |
| 9 | One Rust reader of the tag threshold keeps the signed comparison | No valid program differs. A corrupt negative word is skipped as a tag by that reader and faulted as a block by the others | §7, row TP-1 |

## 3. Condition 56, C-ADT-VIEW: a tag is never read or counted as a block

**Class: acceptance** for settling-target item 1. Rows TB-1, TB-1a, TB-1b.
The requirement is the platform contract's, not the specification's:
[platform interface §5.6](../../design/arch/platform-interface.md#56-the-calling-convention-and-the-value-encodings)
states the two ADT encodings and the one unsigned test.

**Wrong implementations this must reject.**

- The threshold test is added to `read_tag` only; a count operation on a
  tag held in a field still writes through it.
- The view treats only the word 0 as a tag.
- `construct` with no fields still asks the host for a block, so the program
  matches a pointer where it expects a tag.
- A field reader stays reachable on `CLAdt<T>`.

**Evidence.**

| Layer | Observation | Owner | State |
|---|---|---|---|
| e2e | The three nullary cells of `tests/s127_platform_adt_boundary.rs` pass, with their three controls | exists | red at the checkpoint; acceptance when green |
| e2e | A field-less variant with a non-zero tag, held in a field of a parent that crosses, is owned and read through the parent (§6.2, cells 1 and 2) | `test` | required now |
| Compile | A field read on a `CLAdt<T>` does not compile (below) | `dev`(platform) | required now |
| Module | §7 | `dev`(platform) | required now |

**The planted read.** The settling target asks for a read on a tag that does
not compile, proven by a plant. The plant already exists: every in-tree
platform reads a field on a `CLAdt<T>` today.

- *Red:* after row TB-1's platform-crate change-set and before the platforms
  are migrated, `cargo check -p cranelisp-shapes` fails. `dev`(platform)
  records the compiler's error verbatim. It must be the missing-method error
  for `read_field` on `CLAdt<Rectangle>`. Any other first error does not
  prove the claim.
- *Negative leg:* the same read through the block arm compiles, and
  `platform_adt_roundtrip_run` passes on it.
- *Standing fence:* `crates/cranelisp-platform/public-api.txt` lists the two
  readers under `CLAdtBlock` and not under `CLAdt`, and lists no constructor
  for `CLAdtBlock`. `public_api_relocations` compares that file with the live
  surface and has its own detection proof.
- *Not allocated:* a compile-failure test in the suite. It needs a new
  dependency or a nested `cargo` run per test, and the fence above already
  fails on the same regression. A `compile_fail` rustdoc example is
  `dev`'s choice and is not suite evidence.

**What this does not prove.** A product's author still writes an unreachable
tag arm. A read against the wrong constructor is refused at run time, not
at compile time (TB-1b). Both are recorded limits of the row.

## 4. Condition 57, C-RELEASE-BY-TYPE: the last reference releases everything

**Class: acceptance** for settling-target item 2. Rows HR-1, HR-1a. The
requirement is spec [§10.10.3](../../spec/10-io.md#10103-ownership): when the
platform gives up a value it owns, the implementation reclaims that value and
everything it holds.
[Platform interface §5.7](../../design/arch/platform-interface.md#57-ownership-and-release-who-does-what)
assigns the work. An unknown key's ending (cell 9), the registration order
(cell 17) and the key's text are the contract's, not the specification's.

**Wrong implementations this must reject.**

- The host enters the generated release without restoring the count; nothing
  is freed.
- Releases are registered for the types in a platform's signatures and not
  for every schema entry.
- Releases are registered in the live session and not at the linked start,
  or the reverse.
- The key text the platform passes for an applied type differs from the text
  the host maps.
- An unknown key frees the one block and continues.
- An applied key's text is re-rendered or re-escaped where the linked start
  bakes it.
- Releases are registered when a type's module is compiled, so a module
  restored from the cache registers nothing.
- The binary unmaps an earlier release unit itself when a platform loads
  again, while the map still enters it.

**Evidence.**

| Layer | Observation | Owner | State |
|---|---|---|---|
| e2e, `--run` | The two parent cells of `tests/s127_platform_adt_boundary.rs` pass, with their two controls | exists | red at the checkpoint; acceptance when green |
| e2e, `--link` | The same two parent programs balance in a linked executable (§6.2, cells 3 and 4) | `test` | required now |
| e2e | A child taken with `own_field` outlives its parent, and its type appears in no signature (cell 5) | `test` | required now |
| e2e | A parent of an applied type: its field-less variant, and its variant holding a heap child (cells 6 to 8); the heap-child case linked (cell 14) | `test` | required now |
| e2e | A marker naming a key the schema lacks ends the process at the last release: one line on standard error naming the key, status 1 (cell 9) | `test` | required now |
| e2e, warm `--run` | A parent cell balances on a second run that restores the type's module from the cache (cell 15) | `test` | required now |
| e2e, REPL | A parent release returns and balances at the REPL, and again after the entry is rebuilt from its file (cell 16) | `test` | required now |
| e2e | A release inside a macro clause ends the process naming the key (cell 17) | `test` | required now; **safety fence** (below) |
| Module | §7 | `dev`(platform), `dev`(intrinsics), `dev`(backend), `dev`(`src/`) | required now |

**Mode.** S127 ran the parent cells under `--run` only, because mode was not
a variable. It is now. The live session registers releases at one settle
before execution, and the linked start registers them before `main`
(review §11.4.1). The REPL turn, `--run` and the test runner each call the
one readiness step from their own site, so cell 16 observes the REPL's.

**Cell 17 is a safety fence, not acceptance.** A macro clause runs compiled
code before the settle (review §11.4.1; io integration §2.7). `arch`
recommends that the user accept this residual with a cell that pins its
ending.

- *What it fences:* a release that finds no registration ends the process
  and names the key. It never frees one block and continues, and it never
  enters an address.
- *Reachable today.* `qa` ran the program of cell 17 at the checkpoint. The
  clause ran, one block leaked (7 allocations, 6 frees) and the program
  returned 7. A clause that calls nothing balanced.
- *It is the falsifier `arch` names for "registration precedes use",*
  planted. The key it reports is in the platform's schema.
- *It is not a requirement that such a program fails.* When the remedy lands
  (a settle at clause invocation), the cell changes with it to require the
  result and a balanced ledger.

**Re-entry has no e2e cell.** A release whose value holds an `IO` can release
again on the same thread. The wrong implementation, a lock held across the
release, deadlocks in intrinsics' module cell 5, which is the cheapest layer
that discriminates it. An e2e cell needs a platform signature that names a
type with an `IO` field. No fixture has one, and whether the schema admits
one is not established. Named residual (§10.3).

**The placeholder key has no e2e cell.** A schema entry whose key contains
`_` is refused by the release entry (platform releases §5). Backend's module
cell 4 and the binary's module cell 3 observe the refusal and its location.
No in-tree platform has such an entry. Named residual.

**The result direction.** §10.10.3 also says a platform function gives
ownership of its result. `data_result_constructed_by_platform` and
`nullary_result_constructed_by_platform` in the S127 file observe it: the
program matches a value the platform built and the ledger balances. No
in-tree probe returns a parent holding a heap child. The program releases
such a result through the generated release, the path the program-side
control already measures, so the one fact left to the platform is that
`construct` takes its fields without counting them. That is a module
observation (§7), and no e2e cell is added for it.

**What this does not prove.** A marker on a parameter or a result is not
witnessed, so a wrong marker releases by the wrong key (review §10.1). A
release entered from several threads at once is not stressed; the design's
claim is that the release holds no lock, and intrinsics' module cell 5 (§7)
is its evidence. A platform-built result that holds a heap child has module
evidence and no ledger cell.

## 5. Condition 58, C-STAMP-FIRST: a mismatched platform is never entered

**Class: acceptance** for settling-target item 3 and ACT-0993. Row VA-1. The
existing cells for compatible platforms are its **safety fence**. The
requirement is the platform contract's:
[platform interface §5.8](../../design/arch/platform-interface.md#58-version-alignment-before-any-exchange).
The specification says nothing about versions.

**Wrong implementations this must reject.**

- A loader calls the entry and then compares.
- The host accepts a newer stamp, or an older one.
- The REPL warns and loads, as it does for a layout-hash mismatch.
- A platform with no stamp is treated as compatible.
- The linked start compares a constant the compiler baked in, not the stamp
  of the archive it is linked with.

**The fixture shows whether it was entered.** Each refusal platform exports an
entry that writes one sentinel line to standard error and exits with status
97. It never returns a manifest, so a failing run does not corrupt the host
before the test reads it.

- *Three cases, two fixtures.* The review asks for a stamp that differs, no
  stamp, and an entry that would return a larger manifest. After row VA-1 the
  host cannot learn a manifest's size without entering. So the newer-stamp
  platform is the larger-manifest case, and the sentinel is what detects
  entry.
- *Detection proof.* At the checkpoint the host calls any entry it finds.
  Both run cells are therefore red on the sentinel clause first. That red is
  the proof that the sentinel detects, and `test` records it.
- *Direction.* Whether the host refuses older and newer stamps alike is
  decided at the one host function, by a module cell (§7). The e2e cells
  prove each loader's wiring.

**Evidence.**

| Layer | Observation | Owner | State |
|---|---|---|---|
| e2e, `--run` | A platform with a newer stamp, and one with no stamp, are refused; no sentinel (cells 10 and 11) | `test` | required now |
| e2e, REPL | The same two platforms are refused at the REPL (cells 12 and 13) | `test` | required now |
| e2e, linked start | An executable linked with an archive whose stamp differs ends at start; no sentinel (cell 18, control 19) | `test` | required now |
| e2e, `--link` | An unstamped platform is refused at compile time and nothing is linked (cell 20). An unstamped archive under a stamped library fails the link (cell 21) | `test` | required now |
| Module | The one host function, three stamps, an entry that records its calls | `dev`(intrinsics) | required now; the row states the function exactly |
| Fence | Every existing cell that loads a platform still passes: `tests/spec_platforms_adt.rs`, `tests/spec_platforms.rs`, the 1018 print-balance cells, and the cells of `tests/link.rs` and `tests/concurrency_v9_abi.rs` that load the web platform | exists | **safety fence** |
| Fence | The layout-hash symbol changes representation inside this row. The three hash-gate cells of `tests/spec_platforms_adt.rs` and the two round-trip cells discriminate a reader that reads it wrongly | exists | **safety fence**; no new cell |

**ACT-0993's completion evidence, mapped.**

| The action asks for | Here |
|---|---|
| Controlled mismatched cases, including a newer and larger manifest | Cells 10 to 13, 18, 20 and 21 |
| Refusal before an incompatible layout is used | The sentinel clause of each |
| Compatible platforms still load in every supported mode | The first fence row |
| The standing contract's unconditional claim resolved | `design`(platform) has restated §4.3, and platform interface §5.8 states the protocol |

`arch` deletes the action when cells 10 to 13 and 18 to 21 are green.

**What this does not prove.** Opening a library runs its initialisers before
any symbol is read. No fixture is a platform really built at ABI 12; the
unstamped fixture stands for all of them.

### The linked start: how a test makes the two artifacts differ

The compiler opens the dynamic library, and the link takes the archive found
under the same name in the same directories (io integration §2.2). A
platform that is consistently mismatched is refused by the compiler and
never reaches the link. A test produces the skew by placing two builds under
one platform name in a temporary project's `platforms/` directory: the
library from one build and the archive from another (io integration §2.10).

- **An unstamped archive under a stamped library is a link error,** not a
  located refusal (io integration §2.9). The stub imports the stamp as data,
  so the system linker reports the undefined symbol and writes no
  executable. Cell 21 asserts the failure and the symbol's name as a
  substring, not the linker's wording.
- **The newer-stamp case under `--link` with both artifacts has no cell.**
  Every mode reaches the one loader function, cells 10 and 12 observe its
  refusal, and cell 20 observes that a refused platform links nothing.

## 6. Delta for `test`: one dispatch

Write every cell red first, on the source as it is at `7f59af95`. Fixtures
use the platform facade as it is today. `dev`(platform) migrates the fixture
with the other platforms when row TB-1 lands; `test` does not write against
an API that does not exist yet. Each red must fail on the clause named, after
the fixture builds and loads.

### 6.1 Fixtures

**`platforms/adt-probe` gains types and functions.** Existing types and cells
do not change.

| Addition | Shape |
|---|---|
| `Tone` | a sum whose first variant has an integer field and whose second and third have none, so a field-less variant has tag 2 |
| `Painted` | a product with a `Tone` field and an integer |
| `Inner`, `Outer` | `Inner` holds a string and an integer; `Outer` holds one `Inner`. `Inner` appears in no function signature |
| An applied type | a parametric sum in `probe.cl` with one field-less variant and one variant with a field, used in a signature at `Named`. Its marker is written by hand with the schema's key for that instantiation |
| `tone-of` | borrows a `Painted`, takes its `Tone` with `own_field`, returns the tone's tag. It does not release the parent |
| `inner-after-outer` | takes an `Outer` as its last reference, takes the child with `own_field`, drops the parent before the effect is built, and returns the child's integer from the effect |
| `maybe-number` | takes the applied type as its last reference; returns 0 for the field-less variant and the child's integer otherwise |
| `ghost-number` | signature takes a `Named`; its parameter's marker names a key the schema lacks; captures the value, reads no field, returns a constant |

If the applied type's crossing fails before any release for a reason outside
the rows, `test` reports it as defect intake and does not reshape the fixture
around it.

**One new refusal fixture replaces `platforms/shapes-badabi`.** It has no <!-- doc-check: literal reason="Fixture this delta retires" -->
dependency on `cranelisp-platform` and declares no manifest type.

| Platform | Exports | Property |
|---|---|---|
| newer stamp | the stamp symbol, one `u32` holding the literal 999, and the entry symbol | The literal is above any version the project will reach and is not computed from `ABI_VERSION`. No bump re-points it |
| no stamp | the entry symbol only | Stands for every platform built at ABI 12 or earlier |

- Each entry writes its sentinel line and exits 97. Neither has a library
  initialiser that writes anything.
- Symbol names come from `platform_manifest_symbol` and the stamp pattern
  `__cranelisp_abi_version_<name>` (platform interface §5.8), written as
  literals.
- Packaging is `test`'s: one crate copied under two names, as
  `platforms/function-types` is, or two crates. The fixture joins
  `tests/scripts/build-link-prereqs.sh`.
- Each variant also builds an archive beside its library, for the linked
  cells.
- **A compatible twin.** One platform declared with the current
  `declare_platform!`, with no schema and no function, built as a library
  and an archive. It is the compatible half of cells 18, 19 and 21. A test
  composes a temporary project's `platforms/` directory from the builds it
  needs, under one platform name, with the plain file names the first search
  tier accepts. If the three crates export one platform name, one twin
  serves every cell; that is `test`'s choice.
- **The twin's archive comes from the build that makes the exe bundle.** Its
  objects name `cranelisp-platform`'s Rust symbols by that build's crate
  hash, and the link takes them from the bundle. So the twin is a member of
  the root workspace and is built in the setup script's one `cargo build -p`
  invocation (§16.2). The two refusal crates depend on nothing and carry no
  such constraint.
- `platforms/shapes-badabi` is retired with its workspace entry, its setup <!-- doc-check: literal reason="Fixture this delta retires" -->
  script line and `platform_abi_version_mismatch_e2e`. Its mirror of `shapes`
  is never reached once the entry is not called, and it would otherwise be
  migrated to the view as dead code.

### 6.2 Cells

Cells 1 to 9 and 14 to 17 extend `tests/s127_platform_adt_boundary.rs` and
read the ledger as its cells do. Cells 10 to 13 and 18 to 21 go in
`tests/platform_errors.rs`. Cell 22 goes in `tests/spec_platforms_adt.rs`,
beside the hash-gate cells.

| # | Cell | Program | Requires | Red at the checkpoint, predicted |
|---|---|---|---|---|
| 1 | `nullary_field_owned_through_parent` | `tone-of` on a `Painted` whose tone is the third variant | result 2, clean exit | a fault at dispatch: the count is written through the tag |
| 2 | control `data_field_owned_through_parent` | the same with the first variant | result 0. Result only: the function leaks the parent by construction | green |
| 3 | `last_owned_parent_with_string_child_released_link` | the S127 `Named` program, linked | result 7, the linked program's ledger balanced | ledger: one block over |
| 4 | `last_owned_parent_with_adt_child_released_link` | the S127 `Boxed` program, linked | result 7, ledger balanced | ledger: two blocks over |
| 5 | `child_owned_past_its_parent_released` | `inner-after-outer` on an `Outer` whose label is built at run time | result 7, ledger balanced | ledger: two blocks over |
| 6 | `applied_parent_with_heap_child_released` | `maybe-number` on the variant holding a `Named` built at run time | result 7, ledger balanced | ledger over |
| 7 | `applied_parent_nullary_variant` | `maybe-number` on the field-less variant | result 0, ledger balanced | a fault at dispatch |
| 8 | control `applied_parent_dropped_in_program` | the cell 6 value matched and dropped in the program | result 7, ledger balanced | green |
| 9 | `unknown_release_key_ends_the_process` | `ghost-number` on a `Named` built at run time | standard error names the marker's key; exit status 1; the function's constant is neither 1 nor printed | exits with the constant, silently |
| 10 | `newer_stamp_refused_before_entry_run` | a program declaring the newer-stamp platform | non-zero exit that is not 97; no sentinel; standard error names the platform and both versions, 999 and the host's | sentinel, exit 97 |
| 11 | `unstamped_platform_refused_before_entry_run` | a program declaring the unstamped platform | non-zero exit that is not 97; no sentinel; standard error names the platform and says to rebuild it | sentinel, exit 97 |
| 12 | `newer_stamp_refused_before_entry_repl` | the platform declared in a REPL turn | no sentinel; the turn reports the refusal with both versions | sentinel |
| 13 | `unstamped_platform_refused_before_entry_repl` | likewise | no sentinel; the turn reports the refusal | sentinel |
| 14 | `applied_parent_with_heap_child_released_link` | the cell 6 program, linked | result 7, the linked program's ledger balanced | ledger over |
| 15 | `last_owned_parent_released_on_warm_run` | the S127 `Named` program, run twice in one directory with the cache on | the second run: result 7, ledger balanced, and the module trace records a cache hit for `probe` | ledger: one block over |
| 16 | `repl_parent_release_survives_entry_rebuild` | a REPL session whose entry file holds the S127 `Named` program: call `main`; save the entry file with a change that leaves its definitions the same; call `main` again | both calls return 7; the session exits cleanly; the ledger balances against a control session that drops the same parent in the program | ledger over |
| 17 | `release_in_macro_clause_ends_naming_key` | a macro whose clause calls `named-number` on a `Named` built in the clause, drops the `IO` unforced and returns the quoted literal 7; `main` returns the expansion | standard error names `probe/Named`; exit status 1; no result 7 | exits 7 silently, one block over |
| 18 | `newer_stamp_archive_refused_at_linked_start` | `main` returns 0 and calls nothing from the platform; the library is the compatible twin and the archive is the newer-stamp build | the link succeeds; the executable ends by `abort` (signal 6), not with an exit status; no sentinel; standard error names the platform, 999 and the host's version | sentinel, exit 97 |
| 19 | control `compatible_archive_runs_at_linked_start` | the same with the twin's archive | the executable exits 0 | green |
| 20 | `unstamped_platform_refused_before_entry_link` | `--link` with the library and the archive both from the unstamped build | non-zero exit that is not 97; no sentinel; standard error names the platform and says to rebuild it; no executable is written | sentinel, exit 97 |
| 21 | `unstamped_archive_under_stamped_library_fails_the_link` | `--link` with the twin's library and the unstamped archive | `--link` exits non-zero; standard error contains the stamp's symbol name for the platform; no executable is written | the link succeeds |
| 22 | `hash_gate_refusal_with_cached_module_is_reported` | §13's program: a module `other` imported before the `platform shapes` form. Run once; add a field to `Rectangle` in `shapes.cl`; run again in the same directory | the second run exits with a status, not a signal; non-zero; standard error names `shapes` and the layout hash | signal 11, no diagnostic |

- The control for cell 5 is the S127 `Boxed` cell, whose child type is in a
  signature, and the program-side control already in the file.
- The control for cell 9 is the S127 `Named` cell: the same program with the
  right marker.
- Cells 10 and 18 read the host's version from
  `cranelisp_platform::ABI_VERSION` if the test crate can name it, and
  otherwise assert 999 and the word "expected". They do not pin the number
  13.
- Cell 18's door aborts, as the layout-hash refusal at linked start does
  ([platform interface §5.8](../../design/arch/platform-interface.md),
  [integration §2.9](../../design/int/io-integration.md#29-failure-behaviour)).
  Signal 6 separates the refusal from a fault past it, which ends in
  signal 11 or the sentinel. Its line's wording is the bundle's: with the
  host's version asserted, no word such as "expected" is required.
- The controls for cell 15 are the S127 `Named` cell (cold) and
  `platform_adt_roundtrip_cache_restore` (warm, no release owed).
- The control for cell 17 is the S127 `Named` cell: the same call made from
  `main`, after the settle. A clause that calls a platform function on any
  value with a block ends the same way, so no clause variant is a passing
  control.
- Cell 17's program, as `qa` ran it at the checkpoint under the probe file's
  header:
  `(defmacro seven ([] (let [io (named-number (Named (primitives/str-concat "heap" "child") 7))] (quote 7))))`
  and `(defn main [] (primitives/pure (seven)))`.
- Cell 21 is red at the checkpoint for a different reason than it will be
  green: today neither artifact has a stamp and the stub imports none.
  `test` records that the link succeeded.
- The controls for cell 22 exist: `platform_adt_hash_gate_run_refuses` (the
  same drift with no cached module) and
  `platform_adt_roundtrip_cache_restore` (a warm run with no drift). Its
  defect line is `class=uaf locus=src/process_form/platform.rs::handle_platform found=S128 owner=/dev`.

### 6.3 Changes to existing tests

| Test | Change | Why |
|---|---|---|
| The five defect lines in `tests/s127_platform_adt_boundary.rs` | `owner=/dev`; `fixed=S128` when green | `arch` has named the side |
| `tests/platform_errors.rs::platform_abi_version_mismatch_e2e` | removed; cell 10 replaces it | its fixture is retired | <!-- doc-check: literal reason="Names what this delta retires or renames" -->
| `tests/concurrency_poll_edge_guards.rs` | file removed | §8 | <!-- doc-check: literal reason="Names what this delta retires or renames" -->
| `tests/facade_pif_rows.rs::platform_repr_c_field_order_frozen` | the three field-set tables removed; the `#[repr(C)]` clause stays | §8 |
| `// spec:` lines, new and existing | §6.5 | spec §10.10 and §12.8 changed under S128-Q1 and S128-Q2 |
| `tests/spec_platforms_adt.rs`, the comment above `platform_adt_roundtrip_cache_restore` | corrected | it says `CRANELISP_MODULE_TRACE` is read by no source. The binary prints `module-trace: cache hit (.meta valid) for <module>` under it, which cell 15 reads |
| `tests/stdlib_conformance.rs::stdlib_all_public_modules_compile_and_run` | reshaped as §12 states | ACT-1136 | <!-- doc-check: literal reason="Names what this delta retires or renames" -->

### 6.4 Completion criteria

- Twenty-two cells written; nineteen red on their named clause and three
  controls green (cells 2, 8 and 19), on unchanged `src/` and `crates/`.
  `test` returns the transcript and a clause map.
- §12's reshaped stdlib cells green, with the focused binary's wall time
  before and after.
- §6.5's citations applied, and `python3 tests/plan/spec_link_check.py`
  reports none mis-cited.
- The focused run is the touched test binaries only. `test` does not run the
  full suite.
- A fixture that cannot be built as io integration §2.10 describes (an
  archive beside the library, or the two artifacts under one name) comes
  back to `qa` and is not worked around.
- A red that fails anywhere but its clause comes back to `qa` before `dev`
  builds on it.

### 6.5 `// spec:` lines

The specification keeps three requirements at the boundary: the `IO` return,
no function crossing, and ownership (§10.10.3). The encodings, the release
mechanism, the stamp and the layout hash are the platform contract's. A cell
cites the carrier that states what it observes.

**New cells.** The row goes in the note after the citation.

| Cells | Cites |
|---|---|
| 1, 2 | `design/arch/platform-interface.md §5.6` |
| 7 | `design/arch/platform-interface.md §5.6; §5.5.6` |
| 3 to 5, 15, 16 | `spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.7` |
| 6, 8, 14 | `spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.5.6` |
| 9 | `design/arch/platform-interface.md §5.7` |
| 17 | `design/arch/platform-interface.md §5.7; design/int/io-integration.md §2.7` |
| 10 to 13, 18 to 21 | `design/arch/platform-interface.md §5.8` |
| 22 | `design/arch/platform-interface.md §6.4; §5.5.4` |

**Existing lines.** `test` walks the backlinks to the changed sections in
this dispatch. The section numbers still resolve, so the link check does not
find these; the subject moved.

| Test | Cites today | Cites after |
|---|---|---|
| `tests/spec_platforms_adt.rs`: the file header, `platform_adt_roundtrip_run`, `platform_adt_roundtrip_link`, `platform_adt_roundtrip_cache_restore` | spec §10.10, as the C contract with an ADT as a pointer | `design/arch/platform-interface.md §5.6` |
| `tests/link.rs::link_repeated_platform_adt_marshal_does_not_corrupt_heap` | spec §10.10 | `design/arch/platform-interface.md §5.6` |
| `tests/spec_platforms_adt.rs`: the three `platform_adt_hash_gate_*` cells | spec §10.10 | `design/arch/platform-interface.md §5.5.4` |
| `tests/spec_platforms_adt.rs::platform_stdio_print_link` and `platform_stdio_print_run_control` | spec §10.10 | `spec/10-io.md §10.9; design/arch/platform-interface.md §7.3` |
| `tests/s127_platform_adt_boundary.rs`: the two `last_owned_parent_*` cells and `data_result_constructed_by_platform` | spec §12.3.1 | `spec/10-io.md §10.10.3` added beside it |
| `tests/platform_errors.rs`, the four §12.8 lines that remain after `platform_abi_version_mismatch_e2e` goes | spec §12.8 | unchanged: §12.8 still states loading and discovery |
| `tests/platform_function_types.rs`, eight cells | spec §10.10.1 | unchanged: the containment rule kept its text |

The five module tests in `src/platform/tests.rs` that cite §10.10.1 stand
for the same reason. The comment in the `spec_platforms_adt.rs` header that
calls an ADT word "a pointer to a heap value per §10.10.1" is removed with
its line.

## 7. Module evidence for `dev`

`dev` owns these beside the source. The platform design names most of them;
this list adds what it does not.

**`dev`(platform), required now.**

- The seam tests of platform design §4.6, the two field-read cells of §6.1
  with their controls, and TB-1a's refusal with its control.
- *Added:* the view at the boundary. Words 0 and 1,023 answer a tag; 1,024
  answers a block. The view does not read memory, so no block is needed.
- *Added:* the macro's stamp export equals `ABI_VERSION`, and
  `platform_abi_version_symbol` equals the macro's spelling.
- *Added:* the layout-hash export is the hash text and one NUL, and an
  artifact without a header exports a lone NUL.
- The `#[repr(C)]` offset tests updated: `HostCallbacks` has four entries and
  `PlatformManifest` no version. These carry the layout claim alone after §8.
- The recorded compile error of §3.
- *Added:* `construct` takes its counted fields without counting them. A
  string and a block passed as fields each read the same count after the
  call as before it, and the built block reads them back. It is the
  platform's half of "gives ownership of its result" (§4).

**`dev`(intrinsics), required now** (rows VA-1, HR-1b and TP-1 are exact).

- The eight cells of [platform host §8](../../design/intrinsics/platform-host.md#8-evidence).
  Cells 1 and 3 carry their controls: the test release asserts the count it
  receives, and the registered key exits cleanly.
- The predicate cell of [ownership and disposal §8](../../design/intrinsics/ownership-and-disposal.md#8-evidence),
  row TP-1: a word one below the threshold is a tag; the threshold itself
  and a negative word are blocks. *Detection proof, recorded by `dev`:* the
  predicate in its signed form classes the negative word a tag and fails the
  cell. The cell measures the predicate's verdict. That every skip in the
  crate calls the predicate is asserted, with the design's falsifier: a
  comparison against the threshold outside it, found by a source search.
  `review` runs that search on the change-set.
- *Added to its cell 6:* the door with a stamp one below, one above and
  equal to `ABI_VERSION`, and an entry that counts its calls: none, none,
  one. Direction is decided here and nowhere else.
- *Added:* the linked start's door, `cranelisp_register_platform_release`,
  registers a release that the callback then enters, with no owner
  (review §11.2).

**`dev`(primitives), required now** (row TP-1; no public line).

- The token census of [primitives §4](../../design/primitives/primitives.md#4-invariants)
  invariant 17: production source under `crates/cranelisp-primitives` does
  not name `NULLARY_TAG_THRESHOLD`. *Detection proof, in the change-set:*
  red on a reference planted in `marshal.rs`, green once it is removed.
- The existing `sconcat` units over an empty and a non-empty list stay
  green. They measure that the walk ends at `SNil`.
- *Limit, as the design states it:* the census reads a token, so a literal
  1,024 or another spelling passes it. A walk that meets a corrupt word has
  no cell: no program produces one.

**`dev`(backend), required now** (row HR-1c is approved).

- The six cells of [platform releases §7](../../design/backend/platform-releases.md#7-evidence):
  keys byte-equal to the parser's; a transitive free entered at one; the two
  modes agree and the unit owns no GOT; the placeholder refused; nothing to
  release; one path in two JIT modules.

**`dev`(`src/` and the bundle), required now.**

- The six cells of [io integration §2.10](../../design/int/io-integration.md#210-evidence):
  the settle registers what is owed once; replacement drops the earlier
  unit; a refusal is located and stays owed; the stub's order; the bundle's
  init door; a refused load publishes nothing.
- **Cell 6 is the module evidence for §13.2's defect.** A layout-hash
  refusal leaves no `platform.shapes` table and no retained handle. A second
  leg refuses a reload after an accepted load: the earlier table's GOT and
  handle stay. *Control:* a matching type publishes the table backed by the
  library's slab and retains one handle. It is red on today's order, on the
  table being present, and `dev` records that red before the correction.
- *What cell 6 adds to e2e cell 22.* Cell 22 observes the fault's absence
  on one interleaving of a worker and the refusal. Cell 6 observes the
  session's tables directly, on every refusal the staged load covers, and
  it is the only evidence for the reload leg and for a signature refused
  partway through an install.

**Conditional on the two items open with the user (§10.2).** `dev` writes
neither before the ruling.

- *If row DS-1 is approved:* the `PlatformFn` offset tests lose the
  `drop_state` field with the two layout tests that name it, and
  `dev`(platform) records the compiler's error for a `declare_platform!`
  that still writes the key, as §3's plant is recorded. The public-API
  baseline without `PlatformFn::drop_state` is the standing fence.
- *If the binary's signed tag test is aligned in Wave 3:* one cell at the
  binary's test in `src/marshal.rs`, with the three words of the intrinsics
  predicate cell and the same detection proof. If the binary instead calls
  intrinsics' predicate and keeps no comparison, the cell is replaced by
  `review`'s source search.

## 8. R4: the economy of the platform evidence

The audit asks whether retained checks still discriminate. Each row below was
read against what else observes the same fact. `dev`(platform) edits the
crate's files; `test` edits the files under `tests/`.

| Check | What it observes | What else observes it | Decision |
|---|---|---|---|
| `crates/cranelisp-platform/tests/baseline.rs` | The source text of the version constant; names present in and absent from the committed baseline file | The crate's executable version test. `public_api_relocations` compares the committed baseline with the live surface, fails when the tool is absent, and has a detection proof. `arch`'s gate reads every baseline line | **Delete the file.** It keeps no distinct value: it reads a committed file, not the surface, and its list is the S71 delivery checklist | <!-- doc-check: literal reason="Test file this delta deletes" -->
| `tests/concurrency_poll_edge_guards.rs`, both cells | The same source text, twice; names absent from the committed baselines | As above | **Delete the file.** Its waves closed at S96, and a leaked constructor is a baseline line at `arch`'s gate | <!-- doc-check: literal reason="Names what this delta retires or renames" -->
| `facade_pif_rows::platform_repr_c_field_order_frozen`, field-set tables | Field names of three `#[repr(C)]` types, read from the committed baseline | The crate's offset tests observe names, order and offsets on the real types | **Remove the tables; keep the `#[repr(C)]` clause**, which the offset tests cannot observe |
| `crates/cranelisp-platform/tests/worked_examples.rs` | Field reads and tags on hand-built blocks, behind functions that return scalars and skip the loader's IO-return check | `cl_adt_products.rs` and `cl_adt_sums.rs` make the same reads. The real worked examples are `platforms/shapes` and `platforms/adt-probe`, which cross the real loader | **Delete the file.** Its claim to be what an author writes is false, and no assertion in it is distinct | <!-- doc-check: literal reason="Test file this delta deletes" -->
| `cl_adt_sums.rs`, `cl_adt_products.rs` | The wrapper's reads | — | **Keep**, rewritten by `dev` with rows TB-1 and HR-1: no block for a field-less variant, no manual free |
| The crate's `abi_version_is_12` | The constant's value | — | **`dev`'s choice.** It detects no layout fault; its one use is to make a bump deliberate. One copy is enough |
| The stale-version fixture and its literal | A comparison after the entry ran | Cells 10 to 13 | **Replaced** (§6.1) |

After these, one ABI step updates the constant, its rustdoc history, the
offset tests and the baseline. Today it also updates three source-text pins,
a fixture literal with its test's strings, and a field table.

## 9. The constructor-count lead: not a defect today; an ungraded invariant

> **Superseded in part by §18.** This section's probes used types without
> parameters. A type with a parameter refutes "the tag cannot be reached"
> and the mechanism below; the probes and the source reading stand.

`arch`'s lead: no typecheck reader of `NULLARY_TAG_THRESHOLD` exists and the
specification sets no limit on constructors, so a type with more than 1,024
might give a field-less variant a tag that emitted code reads as a pointer.

**Not reproducible. The tag cannot be reached.**

| Probe | Result |
|---|---|
| A module holding only a type with 1,024 field-less constructors, imported; the last constructor matched | exit 7: tag 1,023 reads as a tag |
| The same with 1,025 constructors | refused: "GOT slot table exhausted for module 'big' (1024 slots)" |
| In one file with `main`: the largest type accepted | 1,023 constructors without a data variant; 1,022 with one |
| Controls at 900 constructors, with and without a data variant | exit 7 |

- **Mechanism, by control.** Every constructor takes one slot of its module's
  table. The table has `GOT_TABLE_SIZE` slots, which is 1,024. So a type has
  at most 1,024 constructors and its highest tag is 1,023. The refusal moves
  by one when the file gains one definition, which is what a per-definition
  slot predicts.
- **What would refute it:** a constructor that takes no slot, or a type whose
  constructors are spread over two modules. Neither was found.
- **What is true of the lead.** The source reading is right: nothing compares
  a constructor count with the threshold (`grep` over the workspace finds
  readers in the backend, intrinsics and primitives only). The invariant
  "every tag is below the threshold" holds because two independent constants
  in `crates/cranelisp-types/src/pipeline.rs` are both 1,024. That is not a
  grade. Raising the table size would open the fault with no test failing.
- **A stale record.** The constant's rustdoc says the typechecker validates
  against it. It does not.

**Attribution.** No defect, so no failing test and no severity. The owner of
both the invariant and the stale rustdoc is `arch`, in `cranelisp-types`. It
is outside the focus module and outside rows TB-1 to VA-1.

**The control is row TT-1,** approved by `arch` and scheduled in Wave 2. A
constant assertion in
`cranelisp-types` that the table size does not exceed the threshold makes the
dependency structural for one line, and the rustdoc then states what
enforces it. A test at the capacity boundary would cost two compiles of a
thousand-constructor type on every run and detect the same thing later, so
none is allocated. The lead is also an input for the `cranelisp-types` audit
this sprint proposes.

## 10. Readiness

### 10.1 Position

**Ready for one `test` dispatch on §6 and §12.** Nothing in either section
waits on a decision.

- **Settled:** conditions 56, 57 and 58, with twenty-two cells for `test`
  (§6) and the module evidence of each surface (§7); the refusal fixture and
  the linked-start fixtures (§6.1); the `// spec:` lines (§6.5) and the
  restoration of the cleared annotations (§15); R4's evidence economy (§8);
  the three leads (§9, §13, §14); ACT-1136's remedy (§12).
- **No e2e observable moved in Wave 0.** The specification's change moved
  where three conditions are stated, not what a cell requires. Row TP-1
  changes meaning only on a word no program holds. `design`(int)'s staged
  load is the correction cell 22 already requires.
- **The defect of §13.2** is in scope by the user's ruling. Cell 22 is its
  record and io integration module cell 6 its module evidence.

### 10.2 Open with the user

Neither item changes an end-to-end cell, so neither blocks `test`. Each adds
module evidence only, stated in §7 as conditional.

| Open | If approved | If declined |
|---|---|---|
| Row DS-1: remove the `drop_state:` key and `PlatformFn::drop_state` in the ABI 13 change-set (review §12.5 item 1) | The conditional `dev`(platform) lines of §7. No e2e cell: no in-tree platform declares the key once `shapes-badabi` is retired, and the refusal fixture and its twin do not name the field. The loading fence of condition 58 covers the changed `PlatformFn` layout. Residual 14 closes | No cell. Residual 14 stands, with the claims narrowed to "reserved" |
| The binary's signed tag test in `src/marshal.rs` aligned in Wave 3 (review §12.5 item 2) | One conditional `dev`(`src/`) module cell (§7). No e2e cell: the forms agree on every word a program holds, and the existing macro cells are the fence | No cell. The binary keeps the signed comparison, and risk 9 stands for that one reader. Not taken: the reader is aligned (§17.3), so the platform interface lists no such difference |

### 10.3 Residuals for the user

Each is a limit the evidence will have when every cell above is green.

1. **Library initialisers run before the stamp is read.** The stamp aligns
   cooperating builds; it does not stop a hostile library. Stated by the row.
2. **No platform really built at ABI 12 is tested.** The unstamped fixture
   stands for them.
3. **A marker on a parameter or result is the author's claim.** A wrong one
   ends the process at the last release or misreads a field. Only
   macro-written markers are checked at build time.
4. **The compile-time claim has no test in the suite.** It rests on one
   recorded compiler error and on the public-API baseline (§3).
5. **Release from several threads at once is not stressed.** The claim is
   asserted. *Falsifier:* the allocator's debug checks or an unbalanced
   ledger on a platform that drops wrappers from pool threads.
6. **A field-read refusal on a poll leaf ends the process without
   attribution.** Stated by the design; unchanged.
7. **The tag threshold holds by coincidence of two constants** (§9). Row
   TT-1 makes the arithmetic structural and is scheduled in Wave 2, with a
   planted 1,025 as its detection proof. It does not close the residual: a
   type with a parameter reaches a tag at the threshold (§18).
8. **`platforms/shapes-badabi` is retired,** so settling-target item 1 <!-- doc-check: literal reason="Fixture this delta retires" -->
   covers three platforms. Accepted by the user.
9. **Capture-destructor containment and allocator pairing** stay asserted
   with their falsifiers (platform design §4.2). This sprint does not change
   them.
10. **A macro clause that releases a platform block ends the process**
    (review §11.6 item 2). It fails stopped and names the key; today the
    same program leaks one block and continues (§4). Cell 17 pins the
    ending. Accepted by the user; the remedy and its trigger are recorded
    in io integration §2.7.
11. **Re-entrant release has module evidence only,** and the placeholder key
    has module evidence only (§4).
12. **The REPL loads a platform across a layout-hash mismatch.** Under row
    HR-1 a stale key then ends the process at its first release, naming the
    key (platform releases §5). No cell is added: the warning already names
    the remedy, and `platform_adt_hash_gate_repl_warns_and_loads` holds the
    warning.
13. **A platform library rebuilt without a source edit does not invalidate
    the cache** (§13; int §7.6 known gap 5). Accepted by the user and
    carried then by ACT-1139, which S130 fixed and closed (Git history;
    `tests/cache.rs::rebuilt_platform_with_reordered_effects_rebuilds_its_importer_run`).
    On the paths `qa` probed, the entry's `platform` form still runs the
    gate, so the layout hash is checked on a warm run.
14. **The `drop_state` hook is accepted by the macro and called by nothing**
    (§14). No in-tree platform supplies one. Row DS-1 would close it and is
    with the user (§10.2).
15. **"No cache step" is asserted.** Its falsifier needs a cache written by
    an earlier build, which no test holds. Cell 15 measures that a warm run
    equals a cold one on one build.
16. **One unsigned tag test is asserted per crate** (row TP-1). The
    predicate's verdict is measured in intrinsics and primitives' absence
    of the token is measured; that no other comparison exists is a source
    search. No program observes the difference.
17. **A platform-built result that holds a heap child has no ledger cell**
    (§4). `construct`'s handling of its fields is module evidence.

## 11. Handoffs

| To | What |
|---|---|
| `sprint` | Dispatch `test` once on §6 and §12, before any `dev`; then `qa` accepts the clause map. Put row DS-1 and the binary's tag test to the user; either answer reaches `dev` through §7's conditional lines. Update the suite figure in the root guidance when §12's measurement is in |
| `arch` | Delete ACT-0993 when cells 10 to 13 and 18 to 21 are green. Platform interface §6.6 grades `release` as asserted until condition 57's cells pass; `qa` reports that at Wave 4 |
| `design`(platform) | §14: its poll-leaf authoring design says the hook is the DLL's teardown; nothing runs it |
| `dev`(platform) | §7 and §8, with rows TB-1 and HR-1; migrate `platforms/adt-probe` including the additions of §6.1, and the refusal fixture's twin with the macro. §14: the rustdoc of `HostCtx`, of `PlatformFn::drop_state` and of the macro's `drop_state:` key |
| `dev`(intrinsics), `dev`(primitives), `dev`(backend), `dev`(`src/`) | §7 |
| `test` | §6 including the citations of §6.5, §8's two edits under `tests/`, and §12 |
| `qa` | Accept the clause map after Wave 1. At Wave 4, restore the annotations §15 leaves cleared |

## 12. ACT-1136: the stdlib compile gate, reshaped

**Decided: the remedy is `test`'s, in the §6 dispatch. The action does not
carry.**

**Verified against source.** `tests/stdlib_conformance.rs::stdlib_all_public_modules_compile_and_run` <!-- doc-check: literal reason="Names what this delta retires or renames" -->
is one test function. It runs one `--run` child for each of 37 public stdlib
modules, in sequence, each in a fresh directory with the cache on.

**Measured** (one shot each, idle machine, the existing debug binary):

| Probe | Time |
|---|---|
| One module's child, fresh directory, cache on (the test's shape) | 4.2 to 4.4 s |
| The same child with `--no-cache` | 2.4 s |
| The same child, second run in its directory | 1.1 s |
| All 37 in one directory, in sequence, cache on | 47 s |

- 37 children at 4.3 s is about 160 s idle, which is the test's 242 s under
  suite load.
- Nearly half of each child is writing a cache that no later child reads.
  The test's comment says the cache lets transitive dependencies compile
  once per module. A fresh directory per module makes that false.

**What the evidence needs, and what it does not.**

- *Needs:* every public module compiled from source, not restored; the
  recursive enumeration with no hand-written list; every failing module
  named in one run; the §16.6 refusal leg for `test-runner`.
- *Does not need:* one test function, or a cache write.

**The remedy.**

1. Each child runs with `--no-cache`.
2. The one function becomes several nextest cells over the one enumeration.
   Each cell takes the modules whose position in the sorted enumeration
   falls to it, so a module is in exactly one cell by construction. A cell
   with no module fails. The REPL leg for `test-runner` stays in one cell.
   The number of cells is `test`'s; eight puts each near 15 s.

- *Declined: one shared directory.* It is the cheapest in processor time,
  but every module after the first reach is restored, not compiled, and a
  cache defect would fail a gate whose job is compilation.
- *Not filed: a compiler cost.* A trivial program under the stdlib prelude
  takes 2.4 s without the cache. That is the known prelude cost and is not
  news from this test.

**Class: maintenance.** The gate itself is a safety fence and its
conditions do not change.

**Evidence that the remedy holds.**

- *Still detects.* The `test-runner` leg requires a refusal with its
  wording, so its cell fails if a child's result is not read. The other
  cells are kept from an empty pass by the no-module failure. No planted
  compile fault is allocated: the comparison and the report are unchanged
  code, and a plant would have to write under `stdlib/`.
- *Timing.* `test` records the focused binary's wall time before and after.
  The full-suite figure is read at the Phase 5 acceptance run.
- *Closure.* The criterion is that the acceptance run shows no
  `stdlib_public_modules_compile_and_run_*` cell among its ten longest
  tests. It is met (§17.5).

**What it does not prove.** A cache write for a module outside the
prelude's reach is no longer exercised here. It was never asserted: no
second run read it.

**What then sets the floor** is the suite's total load, not one test
(§17.1). The prediction of a suite near 300 s was wrong: it reads 453 s.

## 13. The cache-restore lead: dismissed as stated; a defect beside it

`design`(int)'s lead: `reresolve_cached_platforms` loads and registers a
platform without the layout-hash gate that `handle_platform` runs, so a
warm `--run` may load a platform whose schema has drifted.

### 13.1 The lead

**The source reading is right. The path was not reached.**

- `reresolve_cached_platforms` (`src/process_form/cache_restore.rs`) calls
  `load_and_register_platform` and runs no gate.
- It runs only inside `try_cache_hit_load`, which restores a *dependency*.
  A dependency whose table records a platform is a miss unless it is the
  entry (restore parity, io integration §2.1). The entry is registered from
  source at session start (`preload_entry_slot_assignments` seeds slots
  only), so its table exists before any restore could claim it.
- So the entry's `platform` form runs `handle_platform` and the gate on a
  warm run.

| Probe (`platforms/shapes`, a copy whose embedded hash header differs by one character) | Result |
|---|---|
| Warm REPL start | the mismatch warning, then `main` returns 12: the gate ran |
| `--run --no-cache` | the located refusal |
| Warm `--run`, and warm `--link` | signal 11 (§13.2). No platform function ran |

- **Attribution: provisional.** That the restore leg is never entered with
  a platform to load is a source reading and three probes, not a
  measurement at the function. *What would refute it:* a run that enters
  `reresolve_cached_platforms` with a non-empty list.
- **What is true of the lead.** A platform library is not a determinant of
  any cache entry (`is_compiler_owned` excludes `platform.` modules from the
  dependency record). That is int §7.6 known gap 5, recorded with its
  falsifier and no user ruling. The gate on the entry's fresh form is what
  bounds it for layout.
- **Taken up.** `arch` accepted that the leg no longer carries the settle's
  ruling (review §12.4), and io integration §2.5 records the reading with
  this falsifier. If the leg is confirmed unreachable it is dead code,
  which is `design`(int)'s to retire.

### 13.2 The defect: a refused platform leaves its table behind

**Reproduced, 12 of 12, with no modified library.** Grade **A**: a fault
with no diagnostic where the platform contract requires a located refusal
that leaves nothing behind (platform interface §5.5.4 and §6.4). The
specification does not state the layout hash.

```
;; other.cl
(defn seven [] 7)
;; shapes.cl
(deftype Rectangle [:primitives/Int w :primitives/Int h])
;; user.cl
(import [other [seven]])
(platform shapes)
(import [platform.shapes [area]])
(import [shapes [Rectangle]])
(defn main [] (area (Rectangle 3 (seven))))
```

Run once with the cache on (exit 21). Add a third field to `Rectangle`. Run
again: signal 11, nothing on standard error.

| Control, differing in one thing | Result |
|---|---|
| The second run with `--no-cache` | the located layout-hash refusal, 6 of 6 |
| `other` imported after the `platform` form, so it is never loaded | the located refusal, 8 of 8 |
| No drift, warm | exit 21, 4 of 4 |
| The gate warns and loads (REPL, the modified-header library) | runs correctly |

- **Mechanism, observed at the fault.** A priority worker is in
  `worker::session_linker`, at `GotTable::load_slot`, loading a cached
  module's object. `session_linker` reads the slots of every table in the
  session. The main thread is in session shutdown. The platform's library
  is not in the process's mapped objects.
- **How it gets there.** `handle_platform` calls `register_platform_in_tc`,
  which wraps the library's GOT in place in the `platform.<name>` table,
  and runs the gate afterwards. On a refusal it returns before the library
  is retained, so the library is closed and the table stays, pointing at
  unmapped memory.
- **Not observed directly:** that the table read at the fault is
  `platform.shapes`. *What would refute the mechanism:* the fault with the
  library still mapped, or the fault surviving a gate that runs before the
  registration.
- **Why existing evidence passed.** The three hash-gate cells run cold with
  only the type module imported, so no cached object is linked after the
  refusal. Mode and drift were variables; a cached sibling was not.
- **Attribution.** `src/process_form/platform.rs::handle_platform`.
  Class `uaf`. Owner `dev`(`src/`), designed by `design`(int). It is not
  the focus module's. Row VA-1's stamp refusal precedes the registration
  and does not have this fault.
- **Record.** Cell 22 is the record once committed; no action is filed.
- **Correction.** `design`(int) stages the platform's table aside, gates
  the staged table, and publishes it only in the step that retains the
  library ([io integration §2.4](../../design/int/io-integration.md#24-registration-checked-aside-published-with-the-library)).
  The session's tables then cannot hold a platform table without its
  library. Its module cell is §7's cell 6. *What returns the attribution to
  `qa`:* cell 22 still ending in a signal with that order built.

## 14. The `drop_state` lead: a stale claim, not a defect

`design`(backend)'s lead: the rustdoc of `HostCtx`
(`crates/cranelisp-platform/src/concurrency.rs`) says the effect node's
state-closure glue runs the `PlatformFn::drop_state` hook, and no host code
calls it.

**Confirmed by source.** A search of the workspace finds `drop_state` only
in the platform crate: the field, the macro that fills it, and two layout
tests. No file under `src/`, intrinsics, backend, types or the bundle reads
it. The one in-tree use is `drop_state: None` in the fixture this plan
retires.

**Not a defect.** No specification text mentions the hook. The two designs
that own the behaviour already say what the source does:
[reactor §2.5](../../design/intrinsics/reactor.md#25-the-await-boundary--effectpoll)
("no platform supplies a `drop_state` hook and nothing calls one", with its
trigger) and io trampoline §12, in its account of the closure's glue. Effect concurrency records the field as
reserved. So nothing is reproduced and no test is allocated.

**What it is:** R4's class, a claim that the code does not meet, in the
focus module's own guidance. The repair is to narrow each claim, not to
wire the hook.

| Claim | Where | Owner |
|---|---|---|
| The closure's glue "runs the (optional) `drop_state` hook" | `concurrency.rs`, `HostCtx` rustdoc | `dev`(platform) |
| "Baked into the host-built state-closure's `drop_glue_ptr`" | `lib.rs`, `PlatformFn::drop_state` rustdoc | `dev`(platform) |
| The `drop_state:` key described as a working teardown hook | `declare.rs`, the macro's rustdoc | `dev`(platform) |
| "The optional `drop_state:` manifest hook is the only teardown the DLL contributes" | `design/platform/poll-leaf-authoring.md` §1 | `design`(platform) |
| "with an optional `drop_state:` teardown hook"; cancellation "calls a `drop_state` export" | [platform interface §6.8](../../design/arch/platform-interface.md#68-the-async-leaf-abi); effect concurrency; the scheduler sequence diagram | `arch`: narrowed to "reserved; no host calls it". The diagram's rendered image is owed |

**The hazard that remains** is an author's, not a test's: a leaf that
declares `drop_state:` compiles, and its private state is never freed.
Whether the macro keeps accepting the key while nothing calls it is row
DS-1, which `arch` recommends and the user has not ruled on (§10.2).
*Falsifier for "no author is affected":* a platform that declares the key.

## 15. The annotations cleared at S128

`spec` cleared six annotations when §10.10 and §12.8 changed. Each was read
against the new text and against the tests that cite it.

| Row | New text requires | Decision | Annotation |
|---|---|---|---|
| §10.10.1, the containment sentence | A platform declaration whose signature contains a function type is rejected, through type arguments and ADT fields | **Restored.** The rule kept its text; only the sentence about callback entries went. The six refusal cells and two controls of `tests/platform_function_types.rs` observe a parameter, an `IO` result's argument and an ADT field, under `--run` and the REPL, and are green in the baseline | `Tested+Neg`, naming the eight cells |
| §10.10.1, the heading | Nothing else: the calling convention is implementation-defined | **Restored** as the roll-up of its one requirement | `Tested+Neg` |
| §10.10.4 | Nothing a program can observe. It names what is implementation-defined and points to the platform contract | **Restored** as a statement with no cell. The contract's own evidence is conditions 56 to 58 | `S128 — statement with no cell` |
| §10.10.3 | Arguments are owned by the platform, the result by the caller, and a value the platform gives up is reclaimed with everything it holds | **Restored at Wave 4.** Its witnesses are the two `last_owned_parent_*` cells of the S127 file, cells 3 to 6, 8 and 14 to 16, and `data_result_constructed_by_platform` for the result; all are green (§17). Cell 5 is the negative direction: reclaiming a parent does not reach a child the platform still owns. The print-balance cells cite §12.3.1 on the test side and stay there | `Tested+Neg`, naming the eleven cells |
| §10.10, the heading | The roll-up of §10.10.1 to §10.10.4 | **Restored at Wave 4.** §10.10.4 states no observable requirement, so it sets no level | `Tested+Neg`, the roll-up of §10.10.1 to §10.10.3 |
| §12.8 | Ownership as §10.10.3, discovery by the search order, the `IO` return | **Restored at Wave 4.** `platform_manifest_not_found_carries_dll_path` and `platform_dll_resolves_on_current_platform` observe loading and discovery; the ownership sentence takes §10.10.3's witnesses and the `IO` return §10.10.2's | `Tested`, naming the two discovery cells |

- **§10.10.2 was not cleared and is corrected here.** It read `[S10]`,
  a pending tag, while the same rule at §8.9.3 names its two module tests.
  It now names them. Without this the §10.10 roll-up could not rise above
  pending.
- **The former §10.10 witness moves.**
  `link_repeated_platform_adt_marshal_does_not_corrupt_heap` observes the
  ADT block encoding under repetition, which is platform interface §5.6.
  The specification no longer cites it (§6.5).
- **§12.3.1** no longer carries the platform clause: the two parent cells
  are green and are named as witnesses. The section stays partial, now
  `S128 — partial`, because the two long-list release cells cite it and are
  red (backend, carried). The annotation did not name them before.
- **No new e2e cell follows from the change.** Every requirement the new
  text states already has a cell in §6.2 or an existing one. The one gap,
  a platform-built result holding a heap child, is module evidence (§4, §7).

## 16. Wave 1: `test`'s delivery, accepted with one return

`qa` read the delivery in the tree and ran the five touched binaries once
(113 run, 25 failed) and the eight stdlib compile cells once (8 passed), on
unchanged `src/` and `crates/`, with the platform libraries the setup script
built.

### 16.1 The clause map

Each red was read at its panic. Every one fails on the clause §6.2 names,
after its fixture built and loaded.

| Cells | Observed | Decision |
|---|---|---|
| 1 | The platform aborts on a misaligned dereference at address `0xa`: the count is addressed through tag 2 | accepted |
| 2, 8 | green | accepted |
| 3, 4, 14 | linked result 7; the linked ledger is 1, 2 and 2 blocks over | accepted |
| 5, 6 | result 7; 2 blocks over. The applied type crosses, so §6.1's intake condition did not arise | accepted |
| 7 | a reported fault in `maybe-number` at dispatch, exit 1 | accepted |
| 9 | exit 43, nothing on standard error | accepted |
| 10 to 13, 20 | the sentinel, exit 97 | accepted; this is the sentinel's detection proof (§5) |
| 15 | the warm run records the cache hit for `probe`, then 1 block over | accepted |
| 16 | both sessions return 7 twice and rebuild; the subject is 2 blocks over the control | accepted |
| 17 | exit 7 | accepted |
| 18 | the link succeeds; the executable writes the sentinel and exits 97 | accepted |
| 19 | the link fails (§16.2) | **returned** |
| 21 | the link succeeds | accepted |
| 22 | the cache hit for `other`, then signal 11; 20 of 20 in `test`'s stress run | accepted |

- The five carried S127 cells are red as at the checkpoint.
- §6.3's edits and §6.5's citations are applied; the link check reports
  none mis-cited and the coverage reconcile reports no dead citation.

### 16.2 Cell 19: the fixture, not the product

**Decided: refit the fixture.** The control stays as §6.2 states it.

- **Observed at the link.** The twin's objects leave
  `cranelisp_platform::HostContext::init` undefined under the crate hash
  `Cs8biMxq6WZBX`. The exe bundle defines it under `Csb1vMltqTj16`, which is
  also the hash `platforms/shapes` asks for.
- **Why.** `test` built the three crates in a workspace of their own, since
  the root manifest was outside its paths. That build compiled a second
  `cranelisp-platform`.
- **Control.** `platforms/shapes`, a root member that uses the same macro,
  links and runs (`platform_adt_roundtrip_link`). The setup script already
  says an isolated workspace suits a library that is only loaded.
- **Not established:** which build input makes the two hashes differ.
- **What would return this to `qa`:** the twin as a root member still
  failing to link.
- **The return to `test`:** make `platforms/abi-refusal/{newer,unstamped,compatible}`
  members of the root workspace; delete the nested workspace manifest and
  its lock file; build the three in the script's one `cargo build -p`
  invocation and drop the second invocation; remove the
  `platforms/shapes-badabi` member and directory and its mention in <!-- doc-check: literal reason="Fixture this delta retires" -->
  `.config/nextest.toml`. Cell 19 is then green and cells 18, 20 and 21 red
  as in §16.1.

### 16.3 Lead: an out-of-tree platform under `--link`

The twin as delivered is what [platform interface §1](../../design/arch/platform-interface.md#1-overview)
calls a platform: a crate outside the compiler's workspace, declared with
the macro. Its archive does not link. One observation; the cause of the
differing hash is not established, and the contract's intent for `--link`
with such an archive was not read. No test and no grade. `arch` decides
whether this is a requirement the link step does not meet or a constraint
the contract should state.

### 16.4 ACT-1136: remedy accepted, closure at Wave 4

| Reading (`test`, one shot each) | Before | After |
|---|---|---|
| The stdlib binary alone, wall | 216 s | 114 s |
| Its longest compile cell | 196 s | 25 s |
| Its longest test | the compile cell | a timeout cell, 61 s |

- The eight cells partition the one sorted enumeration by position; a cell
  with no module fails; children run with `--no-cache`; the REPL leg is in
  the first cell. `qa` ran the eight: all pass, 11 to 20 s each.
- §12's closure reads the full suite; §17.5 has the reading.
- `stdlib/plan-stdlib.md` still names the former single test. That file is
  `dev`'s.

### 16.5 Readiness for `dev`

- **Wave 2 may start.** TT-1 depends on no cell. TB-1's cells (1, 2, 7 and
  the three carried nullary cells) are accepted.
- **Before TB-1:** §16.2's return, so that `platforms/shapes-badabi` is out <!-- doc-check: literal reason="Fixture this delta retires" -->
  of the workspace `dev`(platform) migrates and the twin is in it.
- **Before Wave 3's first change-set:** cell 19 green, confirmed by `qa`.

## 17. Wave 4: the acceptance run on the final tree

2026-12-11. One full run by `qa`, holding the test lock. No focused rerun
was needed: nothing flaked. §20 is the later run on the final tree.

### 17.1 Provenance and numbers

| | |
|---|---|
| Source | `main` at `7f59af95` plus the uncommitted S128 tree: 145 changed paths, 15 of them untracked; `git diff HEAD` SHA-256 `7d9eedaa…3bbaaad1`; the untracked files' content hashes, hashed together, `a0a87454…62c1b026`. Both were read before the run; `qa`'s edits to this plan and the annotation band came after it |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f5b4a6a8…0283ec8b` |
| Build | Incremental, not from `cargo clean`: `cargo nextest run --no-run` rebuilt every workspace crate in 24 s with no compiler warning, then the run used those binaries. The setup script found its artifacts current (0.09 s) |
| Toolchain | rustc 1.99.0-nightly (0e29c21d9), cargo-nextest 0.9.140, Linux aarch64, 14 cores |
| Logs | session scratchpad, `qa-w4/`: `full.log`, `fails.txt`, `provenance.txt`, `build.log`, `clippy-platform-now.txt`, `clippy-platform-base.txt`, `plant.txt` |
| Deviation | The harness moved the run to the background after 180 s. It was the only cargo process until it ended; `qa` started nothing else on the build lock meanwhile |

**Numbers.** 9,908 run, 9,891 passed, 17 failed, 1 skipped, 453 s (7 min
33 s wall with the setup script). The baseline (S127 §19.73) was 9,826 run,
22 failed, 503 s.

| Change against the baseline | Cells |
|---|---|
| Red there, green here | 5: the three nullary cells and the two parent cells of `tests/s127_platform_adt_boundary.rs` |
| New and green | cells 1 to 22 of §6.2, each red or a control at Wave 1 (§16.1) |
| Red in both | 17, name for name |
| Green there, red here | none |
| New and red | none |

**Suite time.** 453 s. The ten longest tests are seven `user_samples`
cells (58 to 115 s), one stdlib timeout cell (101 s) and, at 57 s, one of
the two red capacity cells. No single test sets the floor now: the longest
is a quarter of the wall time.

### 17.2 Every red traced

| Reds | Record | Owner | Grade |
|---|---|---|---|
| 10, `tests/s127_impl_fixed.rs` | ACT-1134: specified, not built | `dev`(typecheck), excluded | as carried |
| 2, `function_result_from_an_overloaded_call_is_typed_before_its_use`, `…_in_a_fixed_position` | defect line; older than S127 | `dev`(typecheck), excluded | as carried |
| 2, `module_capacity_diagnostic_is_located_at_the_exceeding_definition`, `…_repl` | defect line; ACT-1128 | `dev`, excluded | as carried |
| 2, `long_list_release_does_not_exhaust_the_stack_{run,link}` | defect line | `dev`(backend), excluded | as carried |
| 1, `a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild` | defect line; ACT-1127 | `dev`(`src/`), excluded | as carried |

No regression: no red lacks a record, and each of the 17 is in the sprint
plan's exclusions.

### 17.3 Adequacy against the settling target

| Item | Verdict | Evidence, and its grade |
|---|---|---|
| 1. R1, condition 56 | **Adequate** | The three S127 nullary cells and cells 1, 2 and 7 pass, red first: measured. The three platforms compile against the view: `shapes`, `adt-probe` and the exemplar's web platform are built by the setup script and their crossing cells pass. The compile-time claim: `qa` planted `(*owned).read_field("w")` in a scratch copy of `platforms/shapes`; the one error is E0599, no method `read_field` on `CLAdt<Rectangle>`, and the unplanted copy compiles. Measured once. Its standing fence is the baseline, which lists both readers under `CLAdtBlock` only; `public_api_relocations` passes |
| 2. R2, condition 57 | **Adequate** | The two S127 parent cells and cells 3 to 6, 8, 9 and 14 to 16 pass, red first: measured under `--run`, `--link`, a warm run and the REPL. Cell 17 passes as a safety fence. Module evidence is the surfaces' own, read from the run: platform 104, intrinsics 473, backend 612, bundle 6, none failing |
| 3. R3, condition 58 | **Adequate** | Cells 10 to 13 and 18 to 21 pass; the sentinel was observed at Wave 1, which is its detection proof. The fence holds: every platform-loading binary passes (`spec_platforms_adt` 9, `spec_platforms` 15, `platform_errors` 35, `concurrency_v9_abi` 8, the print-balance cells, `link`) |
| 4. R4, as reconciled | **Adequate for `qa`'s part; the rest is by report** | §8's decisions are in the tree: the three retired files are gone, the field tables are removed, `facade_pif_rows` passes 19. The document checker's gate (`citation_drift`) passes. `qa` did not re-read the interior prose, the rustdoc or `arch`'s corrected claims; those are their owners' reports in the dispatch log |
| 5. Standing conditions on `cranelisp-platform` | **Met** | No failing test is attributed to it. `cargo check -p cranelisp-platform --all-targets`: 0 warnings. Clippy, all targets: 1 lint now (`result_large_err` on one function), 3 at `7f59af95` (the same one and two doc-list lints), so none is new. Review findings: one on TB-1 and one on `src/`, both closed, by the dispatch log; `qa` confirmed the TB-1 helper is gone and did not re-read the reviews |
| 6. The public-API delta | **Met, by `arch`'s report** | `public_api_relocations` 4 and `facade_pif_rows` 19 pass on the regenerated baselines |
| Added: cell 22 | **Adequate** | Red 20 of 20 at Wave 1 (signal 11); passes here with a status and a diagnostic. Its two controls pass |
| Added: TT-1 | **Structural for the arithmetic only; the premise is refuted** | The constant assertion is in `crates/cranelisp-types/src/pipeline.rs`. `dev`'s planted 1,025 is its detection proof, by report. The assertion does not bound tags: §18 |
| Added: TP-1 in primitives and the binary | **Adequate as allocated** | Module evidence only; primitives 127 pass. No program observes the difference (residual 16) |

No test attributed to the focus module fails, so nothing of the settling
target is carried.

### 17.4 Residuals

The accepted three, with their classes unchanged:

| Residual | Class of its evidence | State |
|---|---|---|
| 8: `shapes-badabi` retired; item 1 covers three platforms | acceptance, for the three | measured: the three platforms' cells pass |
| 10: a macro clause that releases a platform block ends the process | safety fence (cell 17) | measured: red at Wave 1 on a silent exit 7, green here on the named key and status 1. The remedy and its trigger stay in io integration §2.7 |
| 13: a platform rebuilt without a source edit does not invalidate the cache | none: carried by ACT-1139 | asserted. Cells 15 and 22 measure that a warm run still runs the gate on the paths probed |

Of the other residuals in §10.3: 14 is closed by DS-1. Residual 7 is not
closed by TT-1: §18 measures a tag at the threshold. The
rest stand as stated there: 1 to 6, 9, 11, 12 and 15 to 17.

**Asserted, not measured:**

- the compile-time claim between runs: no suite test plants the read
  (residual 4);
- release from several threads at once (residual 5);
- "no cache step" across builds (residual 15);
- one unsigned tag test per crate, beyond intrinsics' predicate cell and
  primitives' token census (residual 16);
- `dev`'s planted-fault proofs and the reviews, which `qa` consumed from
  the dispatch log and did not repeat.

### 17.5 Dispositions and handoffs

- **ACT-1136: criterion met.** The longest compile cell is 31 s and ranks
  below the tenth longest test (58 s). The suite reads 453 s against 486 s
  and 503 s in S127. `sprint` deletes the action file with its edit of the
  root guidance's figure, since that guidance, the sprint plan and the
  roadmap link the file.
- **ACT-0993: its completion evidence is met.** Cells 10 to 13 and 18 to 21
  are green and the fence holds. `arch` deletes the action.
- **`arch`:** platform interface §6.6 may grade `release` as measured: the
  two cells it names as falsifiers pass in this run.
- **`test`:** `fixed=S128` on the five defect lines of
  `tests/s127_platform_adt_boundary.rs` and on cell 22's line in
  `tests/spec_platforms_adt.rs`.
- **`dev`(stdlib):** the stdlib plan still names the former single compile
  test, as §16.4 of this delta records.

## 18. The slotless-constructor lead: confirmed, a grade A defect

The `cranelisp-types` audit read source that contradicts the mechanism this
delta gives in §9 (finding R1 of the [S128 types audit](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/audits/cranelisp-types-s128.md)): a constructor of a type with a parameter is
registered as a template and takes no slot.

**Confirmed.** A valid program ends on signal 11. The specification sets no
limit on constructors (§5.2.2, §5.2.4) and requires a field-less constructor
to be a bare tag (appendix C §C.6.2).

### 18.1 The reproduction and its controls

`(deftype (Big a) C0 … C1024 (D [:a v]))`, a function
`tell [:(Big primitives/Int) b]` that matches `b` on `[Ck 7 (D v) v _ 91]`,
and `main` returning `(tell Ck)`. Debug binary built from the working tree,
empty prelude, 0.3 s a run, the same on three runs.

| Case | Differs from the reproduction in | Result |
|---|---|---|
| Reproduction: `k` = 1,024 | | signal 11 under `--run`, `--link` and at the REPL |
| Ordinal control: `k` = 1,023, same type | the constructor used, one ordinal lower | exit 7 in all three modes |
| Low control: `k` = 3 in a type of 1,100 | the ordinal, in a type well past the count | exit 7 |
| Position control: `D` declared first, then `C0`…`C1023` | the name at ordinal 1,024 (`C1023`); `C1022` at 1,023 | signal 11 at `C1023`; exit 7 at `C1022` |
| Parameter control: `Big` without a parameter, 1,025 field-less and `D` | the parameter only | refused at registration: "GOT slot table exhausted" |
| Shape control: 1,100 field-less, parameter kept, no `D` | no variant with fields | exit 7 at `C1099`, bare and held in a `(Box a)` that is dropped or opened |
| Disposal alone: `(defn ignore [:(Big primitives/Int) b] 7)` on `C1024` | no match | signal 11; exit 7 on `C1023` |

### 18.2 The mechanism, at its own seam

`CRANELISP_CODEGEN_DUMP='*'` on the reproduction:

- `main` builds the value as `iconst.i64 1024`. Construction succeeds.
- `tell` tests `icmp ult v1, 1024`, which is false, so no tag arm is tried.
  It then tests `icmp uge v1, 1024`, which is true, and executes
  `load.i64 v1+16`: a read at address 1,040.

So registration and construction pass, and the first reader that classifies
the word fails. That reader is a match on a type with both kinds of variant,
or a release of the value. The ordinal decides, not the name or the count.

- **What holds below the threshold:** nothing but the count. A type without
  a parameter is bounded by its module's table, as §9 measured. A type with a
  parameter is bounded by nothing.
- **What would refute this attribution:** a type with a parameter that is
  refused at 1,025 constructors, or a reproduction that still fails with the
  ordinal below 1,024. Neither occurred.
- **Not probed:** ordinals high enough to reach mapped memory, where the
  outcome would be a wrong read rather than a signal. §19 probes the readers
  that classify a field-less-only type by the word.

### 18.3 Attribution

- **Severity A:** a crash on a valid program.
- **Entered at** tag assignment: `crates/cranelisp-types/src/adt_build.rs`
  numbers constructors by position with no bound, and the representation
  gives a tag 1,024 values. The backend's readers do what the threshold's
  contract says.
- **Owner: `arch`,** for the shared invariant in `cranelisp-types`. The
  correction is either a representation that has no such bound or a limit
  on constructors. A limit is a language question for the user, with an
  appendix C entry; `qa` proposes neither.
- **Not caused by S128.** The sprint changed `pipeline.rs` only, among the
  files on this path. It is outside the focus module, so it is carried on
  its failing test.
- **Why coverage missed it.** §9 named "a constructor that takes no slot" as
  the falsifier and probed only types without parameters. The allocation
  that would have found it is this section's parameter control.

### 18.4 Claims this refutes

| Carrier | Claim | Owner |
|---|---|---|
| `NULLARY_TAG_THRESHOLD` rustdoc, `crates/cranelisp-types/src/pipeline.rs` | "Every tag is below the threshold because each constructor of a type takes a slot in one module's table" | `arch` |
| `GOT_TABLE_SIZE` rustdoc, same file | "a type's constructor tags are bounded by the table" | `arch` |
| Architecture review §11.5 | the premise is graded asserted, its falsifier unobserved; item 2's rustdoc text | `arch` |
| This delta §9, §10.3 residual 7, §17.3 row TT-1, §17.4 | "the tag cannot be reached"; residual 7 closed by TT-1 | `qa`: corrected here |

The assertion stays: it holds the arithmetic for types without a parameter.
It is not a bound on tags, and no grade of "every tag is below the
threshold" is available until the correction lands.

### 18.5 For `test`

One file, `tests/generic_ctor_tag_threshold.rs`, sources generated in the <!-- doc-check: literal reason="File this delta asks test to create" -->
test, empty prelude, each cell under `--run` unless stated.

| Cell | Program | Expected | State now |
|---|---|---|---|
| 1 | §18.1 reproduction, `k` = 1,024 | exit 7 | red: signal 11 |
| 2 | the same under `--link` | exit 7 | red: signal 11 |
| 3 | disposal alone on `C1024` | exit 7 | red: signal 11 |
| 4 | ordinal control, `k` = 1,023, same type | exit 7 | green |
| 5 | parameter control | not asserted as a requirement: see below | |

- Cells 1 to 3 fail and are not ignored. Each red must be the signal, read
  from the status, not a compile refusal.
- Cell 4 is the discriminating control and stays green.
- Cell 5 is not committed. The refusal of a type without a parameter is a
  consequence of slot capacity and no requirement states it.
- If the user rules a limit, cells 1 to 3 change to expect the refusal and
  `test` rewrites them then.
- Trace: `// spec: spec/05-definitions.md §5.2.4` on each, and
  `// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch`.
- **New class, for `test` to add to the vocabulary in `tests/AGENTS.md` on
  `qa`'s authority:** `tag-range-overflow`: a value is encoded in a
  representation whose discriminating range it exceeds, so a reader takes it
  for the other category. Instance: a field-less constructor at ordinal
  1,024 of a type with a parameter is emitted as a bare word that readers
  classify as a block (S128). Distinct from `scalar-as-pointer`, where the
  category is unknown at emission.
- Module evidence, a tag-assignment cell in `cranelisp-types`, is `dev`'s
  with the correction.

### 18.6 Acceptance

- The settling target (§17.3 items 1 to 6) is unaffected: the defect is
  outside `cranelisp-platform` and predates the sprint.
- Row TT-1 is accepted as an arithmetic fence only. Its rustdoc and review
  §11.5 state a refuted premise; `qa` recommends `arch` corrects both before
  close, since the sprint wrote them.
- The defect is carried at grade A on cells 1 to 3 and, from §19, cells 6,
  8 and 10, and its correction by
  [ACT-1141](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/actions/ACT-1141-the-type-decides-tag-or-block.md).

## 19. The word-only readers of a field-less type: three confirmed

`arch`'s census for R25 predicted that a type whose constructors are all
field-less, safe in emitted code (§18.1 shape control), is still misread by
the readers that classify by the word alone. Same defect as §18, same
attribution and owner; ACT-1141's closure already names these readers.

Fixture for every probe: `(deftype (Big a) C0 … C1099)`, no variant with
fields, `(defn pick [] :(Big primitives/Int) Ck)`,
`(defn same [:(Big primitives/Int) b] b)`. Debug binary of the working tree,
empty prelude. The control differs only in `k`: 1,023 against 1,024.

| Reader | `k` = 1,023 | `k` = 1,024 | Classification |
|---|---|---|---|
| REPL result display, `src/display.rs` | `(pick)` prints `:(user/Big primitives/Int) Big.C1023` | signal 11 | **confirmed** |
| Trace formatting, `trace_format.rs` | `--run` of `(trace (same Ck))` exits 0; at the REPL the trace shows `"Big.C1023"` as parameter and result | signal 11 under `--run` and at the REPL | **confirmed** |
| `CLAdt::view`, `cranelisp-platform` | a platform function's `read_tag` returns 1,023; the program exits 7 | status 1; stderr reports that `platform.adt-probe/big-tag` "dispatch failed: segmentation fault" | **confirmed** |

- **Seams.** `gdb` places the display fault at `push_adt_heap_value`
  (`src/display.rs:500`, called from line 360) and the trace fault at
  `render_adt` (`trace_format.rs:311`, under
  `cranelisp_trace_param_described`). Both fault at address `0x410`: the word
  1,024 plus the tag offset 16.
- **Controls that isolate the reader.** At `k` = 1,024, `(let [x (pick)] 7)`
  at the REPL prints 7, and `(seven (same C1024))` without `trace` exits 7
  under `--run`. Construction, passing, return and release are sound; only
  the formatter fails.
- **`--run` has no display leg.** `main` returning `(pick)` exits 0 with no
  output at both ordinals. `src/display.rs` is reached from the REPL only.
- **`CLAdt::view`.** `adt::tests::view_classes_words_at_the_threshold_boundary`
  passes: the word 1,023 is a tag and 1,024 a block, for any marker type.
  A program reaches it: `platforms/adt-probe` declares
  `(probe/Big primitives/Int)` with 1,025 field-less constructors, and the
  type is accepted at platform declaration and at load. `gdb` on `big-tag`
  of `C1024` places the fault at `CLAdtBlock::tag`
  (`crates/cranelisp-platform/src/adt.rs:263`), called from `read_tag`
  (line 181) after `view` classed the word as a block, at address `0x410`.
  The frames above it are the effect closure of `big_tag` and the host's
  guarded dispatch; none is the fixture's own code or a release.
- **Why this reader ends with a status and not a signal.** The fault is
  inside a platform dispatch, where the host's trap guard
  (`crates/cranelisp-intrinsics/src/io_guard.rs`) turns it into the
  dispatch diagnostic and status 1. Display and trace run outside that
  extent.
- **Controls that isolate `view`.** `big-tag` of `C1023` returns 1,023
  through the same function, library and schema. `big_tag` takes no
  ownership and releases nothing, so no release runs in the platform.
- **What would refute these:** a fault that persists at `k` = 1,023, or one
  that occurs without the formatter or, for `view`, outside `read_tag`.
  None occurred.
- **Not probed:** `CLAdt::construct` of a field-less tag at or above the
  threshold. It refuses by assertion, as its rustdoc states, so a platform
  cannot build `C1024`. ACT-1141 carries it with the readers.

### 19.1 Cells 6 to 11

In `tests/generic_ctor_tag_threshold.rs`. Sources generated in the test,
empty prelude, fixture as above with constructors `C0`…`C1024`.

| Cell | Program | Expected | State |
|---|---|---|---|
| 6 | REPL: `(pick)`, `k` = 1,024 | stdout contains `:(user/Big primitives/Int) Big.C1024` | red: signal 11 |
| 7 | REPL: `(pick)`, `k` = 1,023 | stdout contains `:(user/Big primitives/Int) Big.C1023` | green |
| 8 | `--run`: `main` matches `(trace (same C1024))` and returns 7 when the call's result string is `"Big.C1024"` | exit 7 | red: signal 11 |
| 9 | cell 8 with `k` = 1,023 | exit 7 | green |
| 10 | `--run`: `big-tag` of `C1024`; `main` returns 7 when the tag is 1,024 | exit 7 | red: status 1, dispatch fault |
| 11 | cell 10 with `k` = 1,023 | exit 7 | green |

- Cells 6, 8 and 10 fail and are not ignored. Cells 7, 9 and 11 are the
  discriminating controls.
- **Wrong implementations rejected:** a formatter that guards the read and
  prints a placeholder or the bare number (cells 6 and 8 require the
  constructor's name); a platform reader that guards the read and returns
  another number (cell 10 requires 1,024); a constructor limit (each cell
  refuses a compile or load error before it reads the status).
- **Fixture.** `platforms/adt-probe` carries `(deftype (Big a) C0 … C1024)`
  in `probe.cl`, the marker `BigInt`, the function `big-tag` and the
  schema entry `(probe/Big primitives/Int)`.
- Trace: cells 6 and 7 `// spec: spec/12-runtime.md §12.9.4`; cells 8 and 9
  `§12.9.5`; cells 10 and 11 `// spec: spec/05-definitions.md §5.2.4`. Reds
  carry §18.5's `// defect:` line with the locus unchanged, since the defect
  enters at tag assignment.
- If the user rules a limit, cells 6, 8 and 10 change with cells 1 to 3
  (§18.5).
- All reds trace to ACT-1141. No new action.

### 19.2 Acceptance of `test`'s delivery

2026-12-12. `qa` ran three targets on the working tree, nothing else:
`generic_ctor_tag_threshold` (10 run, 4 passed, 6 failed, 0.8 s) and
`s127_platform_adt_boundary` with `spec_platforms_adt` (31 run, 31 passed,
1.7 s). `qa` repeated cells 10 and 11 by hand in a scratch directory and
ran cell 10 under `gdb`.

**Accepted: cells 6 to 11.**

| Cell | Clause | Fails or passes on |
|---|---|---|
| 6 | the REPL displays the constructor | the status assertion: signal 11, after the banner and prompt reached stdout and with an empty stderr |
| 8 | the trace result names the constructor | the status assertion: signal 11, empty stderr |
| 10 | the platform reads the tag | the status assertion: status 1 with the dispatch-fault line; stderr holds no compile or load error |
| 7, 9, 11 | the same programs one ordinal lower | pass |

- No red is a setup failure: each helper asserts first that stderr holds
  neither `error:` nor `failed to load`, and each control runs the same
  source and fixture.
- The `// spec:` and `// defect:` lines are as §19.1 states.
- **One observation, not a return.** Cells 10 and 11 regenerate the `Big`
  declaration and discard whatever follows it in the on-disk `probe.cl`,
  where `tests/s127_platform_adt_boundary.rs` includes the file whole. A
  type added after `Big` would make both cells fail at load on the layout
  hash. That failure is loud and names its cause, so it is left to `test`.

**The fixture change weakens no S128 acceptance cell.**

- `tests/s127_platform_adt_boundary.rs` is the only other test that loads
  `adt-probe`. It includes the on-disk `probe.cl`, so its programs and the
  schema changed together; the layout-hash gate would refuse them
  otherwise. Its 22 cells pass, each on its unchanged result and balance
  assertions. `spec_platforms_adt` uses `shapes`.
- The change adds one type, one marker, one function and one schema entry.
  No existing type, function, signature or `adts:` entry differs for it.
- A type with a parameter takes no table slot (§18), so the 1,025
  constructors do not approach the module's capacity. The slowest boundary
  cell is 1.0 s.
- Not checked: the earlier timings of these cells. No record of them
  survives the Wave 4 scratch logs.

**Classification.** Platform `view` is confirmed (§19, table). All three
readers are one defect with §18: grade A, entered at tag assignment in
`cranelisp-types`, owner `arch`, carried by ACT-1141.

**The focus module.** Cell 10 faults in `cranelisp-platform` code and is
not attributed to it. `view` classes the word as platform interface §5.6
states; the word is wrong when it arrives. So §17.3 item 5, "no failing
test is attributed to it", stands. This is `qa`'s attribution; the
[delivery method](../../sprints/METHOD.md#delivery-principles) would
require the fix in this sprint if the user attributes the cell to the
platform instead.

### 19.3 The red set of the close run

Measured by the run of §20.

| Reds | Cells | Record |
|---|---|---|
| 17 | the carries of §17.2, name for name | as there |
| 3 | `nullary_constructor_at_1024_matches_run`, `…_matches_link`, `…_disposed_without_match` | ACT-1141 (§18.5) |
| 3 | `fieldless_generic_constructor_at_1024_displays_repl`, `…_trace_result`, `…_platform_tag_read` | ACT-1141 (§19.1) |

**23 failed.** Any red outside these 23 names is a regression.

## 20. Phase 6b: the acceptance run on the final tree

2026-12-12. One full run by `qa`, holding the test lock. No focused rerun
was needed: nothing flaked.

| | |
|---|---|
| Source | `main` at `7f59af95` plus the uncommitted S128 tree: 156 changed paths, 24 of them untracked; `git diff HEAD` SHA-256 `4f272db0…f31eb451`; the untracked files' content hashes, hashed together, `20240e4a…54c46e42`. Both read the same before and after the run; `qa`'s edit of this section came after it |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f5b4a6a8…0283ec8b`, as at §17.1 |
| Build | Incremental: `cargo nextest run --no-run` finished in 25 s with no compiler warning from the workspace (cargo's future-incompatibility note on the `nix` dependency is the only warning). The setup script found its artifacts current (0.09 s) |
| Toolchain | as at §17.1 |
| Logs | session scratchpad, `qa-6b/`: `full.log`, `fails.txt`, `provenance.txt`, `build.log`, `doccheck.txt` |
| Deviation | The harness moved the run to the background after 180 s, as at §17.1. It was the only cargo process until it ended |

**Numbers.** 9,918 run, 9,895 passed, 23 failed, 1 skipped, 439 s (7 min
20 s wall with the setup script). The run count is §17.1's 9,908 plus the
ten cells of `tests/generic_ctor_tag_threshold.rs`; the lib tiers of
`cranelisp-types` and `cranelisp-platform` run as many cells as at §17.

| Change against §17 | Cells |
|---|---|
| Red in both | 17, name for name |
| New and red | 6: the cells of §19.3 under ACT-1141 |
| New and green | 4: the threshold file's controls |
| Green there, red here | none |

**No regression.** The red set is §19.3's 23 names exactly. The six
ACT-1141 cells fail on the signatures §18 and §19.2 record: signal 11, or
status 1 with the platform's dispatch-fault line; none fails at setup.
Every `user_samples` and example cell passes on its changed sources.

**Suite time.** 439 s, the figure for the root guidance, which `sprint`
edits. The ten longest tests are nine `user_samples` cells (56 to 112 s)
and one stdlib timeout cell (98 s).

**Document checker.** `python3 .agents/tools/check_documents.py --root .
--config standing-documents.toml` exits 0: 522 documents, 0 findings.

§17.3's adequacy verdicts and §17.4's residuals stand unchanged: no cell
they rest on changed colour.

## 21. Close: ACT-1136 is closed

2026-12-12, Phase 7. `sprint` deleted the ACT-1136 action file and set the
root guidance's suite figure to about 440 s at 9,918 tests, §20's reading.
§17.5's criterion stands met; nothing of the action is carried.
