# Sprint 130 architecture review (Phase 2)

Working packet for the Phase 2 → Phase 3 checkpoint, with the Phase 3
decisions on rows IV-1, DG-1, CE-1, MC-1, RT-1, MP-1, MP-1a, MP-1b, MP-1c, MP-1d, MH-1, MH-1a and MH-1b (§3.1, §3.4, §3.5, §3.8,
§3.9, §3.10, §3.11), the Phase 5 decision on row SH-2 (§3.12), the Phase 3
measurements of rows EL-1 and R18-1 (§3.2, §3.5) and the Phase 3 assessment
of the ruled capacity floor (§2.2). `arch`, 2026-12-13, at
`main` `cacc2f7a`. Retired at the S130 close, when its rows are reported. The
rows are listed in
[the public-API batch record](../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124)
and cited by label: IV-1, EL-1, LH-1, CE-1, DG-1, R18-1, MC-1, TS-1, RT-1, MP-1, MP-1a, MP-1b, MP-1c, MP-1d, MH-1, MH-1a, MH-1b, SH-2.

- Phase 2 built and ran nothing except source searches and the document
  checker. Every source reading below was made by opening the file named. The
  Phase 3 measurements ran probes from a scratch directory; §2.2, §3.2 and
  §3.5 state each method.
- Grades, attributions and the failing cells are `qa`'s. The language
  questions are the user's; §2 states only what each answer would cost.
- Each item's record was verified against its `refers_to` sources first; §8
  lists what was opened and what was found stale.
- **Source state, 2026-12-16 (Phase 6a).** The readings below are of
  `cacc2f7a`. Every row except CE-1 has since been built, reported at the
  [S130 Phase 5 checkpoint](../design/arch/interfaces.md#s130-phase-5-checkpoint-2026-12-16)
  and confirmed by the user (2026-12-16). That section says where each
  contract now lives. FIXME 0929 is closed, and register row R26 is graded.
  Row TS-1's search was wrong in one place: one committed test did assert a
  retirement restored by decoding, and the step moved its retirement after
  the decode.

## Verdict

Signed off for Phase 3, subject to the user's decisions in §7.

- **Seven items cross a crate boundary.** The impl-fixed trait variable (row
  IV-1), typecheck's large errors (row EL-1), the layout-hash header (row
  LH-1), the codegen subject (row CE-1, amended in Phase 3 and not built in
  S130 by the user's ruling), the long-list
  release (row DG-1, approved in Phase 3), R18's remaining default (row
  R18-1, measured and approved in Phase 3, built in S130 by the user's
  ruling) and the
  module-capacity diagnostic (row MC-1, found and
  approved in Phase 3). §3 states each.
- **IV-1 was escalated and the user decided to build it.** It changes how
  every scheme states a bound, which every compiling context reads. `arch`
  fixed the exact lines in Phase 3 (§3.1): types 19 added, 4 removed, 7
  changed. One rule is stated and not represented, and the
  pasteable display cell needs more than the row (§7).
- **Every other in-scope item stays inside one crate** or changes no public
  item (§1). Two of them still owe a `CACHE_SCHEMA_VERSION` step (§4).
- **`ABI_VERSION` stays at 14** unless the user chooses a larger slot
  table (§2.2).
- **This implementation does not meet the ruled capacity floor in general**
  (§2.2, assessed in Phase 3). Its limit is 1,024 slots, not 1,024 callable
  symbols; the two agree only for a module of single-slot symbols. Row MC-1
  still holds.
- **A re-established trait needs no public line** (row RT-1, §3.9, approved
  in Phase 3). Publication admits it; cells W4 and W5 turn green through the
  path every redefinition takes.
- **A child declaration installs no short name** (row MP-1, §3.10, re-sized
  on the user's ruling "D", 2026-12-14). The binary stops writing the
  child's alias and its spec resolver returns the spelling. No public line;
  typecheck changes only at row MP-1d's two calls. Row MP-1a retires one
  types function, −1.
  Rows MP-1b to MP-1d give `super` one reader in types, carry it typed in
  an import or export spec, and have the alias walk read it for qualified
  references and the module-name commands: types +9 and 3 changed,
  frontend +0. It fits S130; the work is
  respelling what uses the short name.
- **ACT-1142 is not triggered** by any row as drafted (§3.7).
- **The plan's wave shape omits two steps the boundaries require:** a types
  step before typecheck, and a frontend step between them (§5).
- **Three scope adjustments were recommended** (§6): build ACT-0972 outside
  S130; build FIXME 0915's projection only if `qa` finds a public trigger; hold
  FIXME 0929 to a Phase 3 measurement. The user ruled on the last two on
  2026-12-13: FIXME 0915 is carried and row R18-1 is built.

## 1. Each scope item

"One crate" means no inter-crate public item, persisted shape or ABI changes.
The binary has no baseline; its changes take the same gate with the source
diff as evidence.

### 1.1 Language questions (settling target item 1)

| Item | Crosses a boundary? | Where stated |
|---|---|---|
| ACT-0985, a bound on a non-`Self` method variable | No row of its own under either answer. It reads the representation IV-1 changes | §2.1 |
| ACT-1128, the module definition cap | Ruled: a floor of 1,024 callable symbols. The implementation's 1,024 slots meet it for single-slot symbols only; each change that would close the gap is costed | §2.2 |
| ACT-1119, a type exported without its constructor | If accepted: a frontend-to-typecheck declaration field, and a cache step | §2.3 |
| ACT-1120, a primitive that orders strings | If accepted: one primitives declaration row, no Rust item | §2.4 |
| ACT-1009, restoring a last known good state | The binary only, unless the contract needs a retained prior generation | §2.5 |
| ACT-0972, the rest marker's representation | If a structural node is ruled: five crates and the seeded `Sexp` type | §2.6 |
| L-7's second face; §5.13.2's second clause | No. The binary and the REPL specification | — |

### 1.2 Rulings already given (item 2)

| Item | Finding |
|---|---|
| ACT-0995, `(mod q)` after `(import [q])` | One crate, `src/`. `record_submodule_on_symbol_table` appends to the live table, so the refusal precedes it. It reads the module's own import records |
| ACT-1117, `Result` leaves `primitives` | No baselined item: the seed was the binary bootstrap's `register_result_type` (removed in Wave 5) and no crate names the type. Owes a cache step (§4). §3.6 |
| ACT-1112, `race` becomes a library definition | No baselined item. The backend's crate-private `IoCombinator::Race` arm and `compile_race` go; the binary's seed goes. Owes a cache step. §3.6 |
| ACT-1134, the impl-fixed trait variable | Crosses types, frontend, typecheck and the binary. Row IV-1, §3.1 |

### 1.3 Failing tests (item 3)

| Cells | Finding |
|---|---|
| typecheck: the overloaded-call result (2) | One crate on the evidence read. The defect line names `crates/cranelisp-typecheck/src/program` |
| `src/`: L-1, L-7, ACT-1127 | One crate. L-1's own record says "one surface and no public API" |
| `src/`: the module-capacity diagnostic (2) | Types, typecheck and the binary. Phase 2 recorded it as one crate; `design`(int) showed in Phase 3 that the kind and the location are both lost before the binary. Row MC-1, §3.8 |
| backend: a long list's release (2) | The glue's traversal is the backend's interior; the fix adds one intrinsics catalog entry. Row DG-1, §3.5 |
| platform: L-3 | A change of meaning of a public function of `cranelisp-platform`. Row LH-1, §3.3 |

### 1.4 Defect intake (item 4)

| Item | Finding |
|---|---|
| ACT-1132, scheduler records keyed by module | One crate. Every path is in `src/scheduler.rs` |
| ACT-1123, a dotted member through a re-export | Not a defect: built in S127, nine green cells ([S130 evidence delta §4](../tests/plan/s130-evidence-delta.md)). No fix, so no signature changes |
| ACT-1022, a match-arm push leaks two allocations | Not a defect, by `qa`'s intake (the same section). No boundary |
| FIXME 0889, 46 unfreed allocations | Not a defect, by `qa`'s intake (the same section). No boundary |
| FIXME 0800, a `def`-bound function | `stdlib/` only, on the user's choice of option A, B or C |
| FIXME 0915, the codegen subject | Crosses backend and the binary. Row CE-1, §3.4 |
| FIXME 0929, R18's remaining default | Types, with typecheck and the binary as callers. Row R18-1, measured, §3.5 |
| ACT-1139, a rebuilt platform and the cache | Grade A by `qa`: a cached importer silently calls a different platform effect ([S130 evidence delta §3.1](../tests/plan/s130-evidence-delta.md#31-act-1139-a-rebuilt-platform-does-not-invalidate-the-cache)). The binary only; no persisted shape changes. Owes a cache step. §3.6 |
| The two S128 carries with no grade | `qa`'s grading. No architecture |

### 1.5 Items 5 and 6

- **ACT-1135, typecheck's large errors.** The large type is not typecheck's.
  Row EL-1, §3.2.
- **Standing conditions.** §3.7 and §4.

## 2. What each language answer would mean

`arch` decides none of these. Each entry is what bears on sequencing or a
gate.

### 2.1 ACT-0985: a bound on a caller-chosen method variable

- **Read in source.** A trait method's parameters are resolved by
  `resolve_trait_sig_type_expr` (`crates/cranelisp-typecheck/src/traits/registry.rs`),
  a resolver with no constraint sink. A `defn` parameter takes the
  try-type-then-trait path in `program/register.rs`. The refusal is that
  difference.
- **If legal:** typecheck's interior. The published method signature already
  carries its parameters as written (`TraitMethodSig.params`), so a bound is
  representable today, and an applied bound becomes representable with IV-1.
  No row beyond IV-1.
- **If not legal:** a located diagnostic at the declaration. Typecheck's
  interior, with the frontend if the refusal is syntactic.
- **Sequencing.** Rule it before IV-1's exact lines are fixed in Phase 3. A
  "legal" answer adds read sites to the bound representation that IV-1
  migrates, and the two are then one migration instead of two.

### 2.2 ACT-1128: the module definition cap

**Ruled by the user, 2026-12-13 (S130-Q1):** a module holds at least 1,024
callable symbols, and each implementation states its limits against that
floor. `arch` assessed this implementation against it in Phase 3. Every
number below is measured at `cacc2f7a` with the debug binary, from a scratch
directory, with no prelude.

**Finding.** This implementation's limit is 1,024 *slots* a module
(`cranelisp_types::GOT_TABLE_SIZE`), and a slot is not a callable symbol.

- **It meets the floor in one case:** a module in which every callable
  symbol takes exactly one slot and nothing else takes any. `main` and 1,023
  plain concrete `defn`s compile and run under `--run` and `--link`, and
  load by import in the REPL. One more is refused in each mode.
- **It does not meet the floor in general.** One symbol can take several
  slots, and slots go to callables the user did not write.
- **No fixed table meets the floor read strictly.** The instances one
  definition can demand are unbounded: each distinct nesting of a generic
  type is another instance. A guarantee of 1,024 symbols whatever they
  demand is the "no cap" architecture below.
- **Session history lowers the capacity only in the REPL.** A fresh batch
  compile and a file reload start from an empty table.

**What takes a slot** (`crates/cranelisp-types/src/module.rs`: the private
mint, reached from `settle_checked_concrete`, `install_concrete`,
`install_instance`, `install_extern`, `install_macro` and
`install_overloaded`, and `mint_publication_slot`). Each row is the fall in
the largest count of plain `defn`s that still fits when the form is added
to the fixture.

| Written form | Slots | A callable symbol a user would recognise? |
|---|---|---|
| A concrete `defn` | 1 | Yes, one |
| A generic `defn`; a generic type's constructor or accessor | 0 | Yes, one each. It is a template; it takes no slot where it is defined |
| A `defn` of two arities | 2, one an arm | One symbol |
| A `defmacro` of three clauses | 3, one a clause | One symbol |
| A sum type of three constructors, one field-less | 3 | Three symbols |
| A product type of two fields | 3: the constructor and two accessors | Three symbols |
| Two `impl`s of a one-method trait | 2, one an impl method | One symbol, the trait's method; the trait's own declaration takes none |
| A use of a generic function or constructor at a type new to the module | 1, an instance, in the *using* module | No. The user wrote the use, not the instance |
| The REPL's expression wrapper | 1, held across turns and reused | No |
| A retired slot | 1 | No |

- *Measured in real code.* The exemplar's test program and the standard
  library it loads make 55 modules. The largest uses 65 slots. A module
  takes between 1.0 and 2.3 slots a written binding, and instances are up to
  1.3 times the written bindings. At those ratios a module reaches 1,024
  slots between about 450 and 1,024 callable symbols.

**Where retired slots come from, and when the capacity returns.**

| Path | Retired slots | Measured |
|---|---|---|
| `--run` or `--link` of a new or edited source | None. The table starts empty | The boundary is 1,024 |
| `--run` of an unchanged source after a REPL session | Restored with the entry's cache, and harmless: every written definition already holds its slot, and instances and the wrapper are released and minted again | 1,011 definitions and 13 restored retirements run, with the preload traced. `--link` not measured |
| A file reload in a session (a save) | None. The rebuild's table starts empty on the same table address | `repeated_rebuilds_reuse_got_slots_while_increments_retire_theirs` (`src/session_v4/persistence_tests.rs`), read, not run |
| REPL turns: a body-only redefinition, an expression of any type, a generic and its instances redefined | None | 1,100 turns of each; none retired |
| REPL turns: a redefinition that changes a callable's type, or a macro's clause count | One a turn, until the module's next reload. A type change that a dependent blocks is refused (measured for a caller in another module), so a callable retires only when no recorded dependent holds it | A module of one callable is full at the 1,024th change |
| A REPL restart, entry module, backing file not edited outside the REPL | **Kept.** The entry preload restores them from `.meta.json` | The same module restarts full: its file is one `defn` and every new definition is refused |
| A REPL restart after the file is edited outside the REPL; a dependency module the session redefined | None. The module is compiled from source into an empty table | Both measured |

- *The restart row is the defect in this table.* A save returns the
  capacity and a restart does not. The refusal's text says "in one
  session", which is false there and in a batch run. Row MC-1 replaces the
  text (§3.8).
- *The record that deferred this is stale.*
  [Backlog item 0466](../design/arch/backlog/performance.md#0466--got-frozen-slot-reuse-at-session-load-deferred-indefinitely)
  costs a kept retirement at 8 bytes of table. The table is fixed, so the
  cost is capacity. Corrected there.

**What would restore the floor.**

| Change | What it buys | Cost | S130 |
|---|---|---|---|
| **Row TS-1: a retired slot lasts for its table, not for its file.** `retired_slots` is not persisted | A restart returns the capacity, as a save does. History then lowers the capacity within one REPL session only | Types: one attribute on a private field; public API +0. `CACHE_SCHEMA_VERSION` +1, a persisted shape. No ABI step. One cell and one module row | Fits. It reverses the user's S100 deferral of item 0466, so it is the user's to schedule |
| A larger table, for example 4,096 slots | The floor holds for any module up to 4 slots a symbol, against 2.3 measured. Still not the strict floor | One constant. `ABI_VERSION` 14 → 15 by the platform crate's bump rule (ii), a cache step, every platform rebuilt. 24 KiB more a module, in each table, each object and each trace swap's copy | Fits mechanically. It is the sprint's only ABI step |
| Reuse of a retired slot inside a session | The REPL's capacity stops depending on history | A retired slot may still be held by a value an earlier expression made, which no call edge records. Reuse needs a retention owner for every such holder ([Principle 22](../design/arch/principles/22-published-pointers-have-retention-owners.md)) | Does not fit |
| A table that grows without moving | The strict floor, and no cap | A segmented table in types, the backend's slot load, the trace swap, primitives' static table and the platform macro. `arch` would escalate it | Does not fit; decision D2 |

- **TS-1, measured** with a probe binary built from the one-attribute
  change, which was then reverted.
  - *It returns the capacity.* A one-`defn` module filled by 1,023 type
    changes accepts a definition after a restart, at slot 0. Its written
    definition keeps slot 1,023.
  - *It changes nothing inside a session.* 1,100 type changes still fill
    the module at the 1,024th.
  - *A cached importer is not served stale.* `other` imports the entry and
    calls `q`, and is cached while `q` returns an `Int` from slot 0. A
    session that does not load `other` changes `q` to return a `String`.
    After a restart a new definition takes slot 0. `other`, loaded again,
    returns the string, under the probe binary and under the current one.
  - *Why that holds.* An importer's cache record is keyed by each
    dependency's source hash and written slot layout
    (`src/cache/dependency_record.rs`, `derivation_key`). An object that
    embeds a retired index was compiled against a layout the dependency no
    longer has, so it is a miss. A decoded table holds no compiled code, and
    a module's own object is written with its metadata.
  - *The three questions.* Bounded context: yes. The table owns its slot
    claims, and how long a retirement lasts is its fact; integration keeps
    the preload's policy of which bodies to release. Simple API: yes. No
    item is added, and integration drops nothing by hand. Strongly typed:
    yes. A restored table cannot hold a retirement, so the state "retired
    in a session that no longer exists" has no representation
    ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md)).
    Not chosen: a release call in the preload, beside `release_callable`.
    It is one public line and leaves the dependency restore path to
    remember the same call.
  - *Grade: asserted with a named falsifier,* measured in the two cells
    above. Falsifier: a cached object that relocates against a module's
    table at an index the table has since reissued. The full suite has not
    run under the change; cache cells that pin a restored retirement would
    change with it.
- **The larger table, measured** with a probe workspace built at 4,096 and
  reverted: 4,096 plain definitions fit and one more is refused; the
  exemplar's tests pass with the same time and peak memory as at 1,024. A
  full module is slow: 4,096 definitions compile in 30 s against 2 s for
  1,024, which is ACT-1128's other half. No source assertion ties the table
  size to another constant.

**`arch`'s position.** Build TS-1 in S130; the user decided so on 2026-12-13
("build now"). Do not
take an ABI step in S130 for a larger table: no size is the strict floor,
the largest module in the repository uses 65 slots, and the step can ride
the next ABI change made for another reason. Until the table grows, the
honest limit statement is in slots, with the table above as its counting
rule, and conformance to the floor is "met for single-slot symbols only".
Both are the user's (§7, D2).

### 2.3 ACT-1119: a type exported without its constructor

- **If accepted.** The declaration form gains a way to mark constructors
  private, so the frontend's `TypeDef` carries it to typecheck: one types row,
  and a cache step because the accepted programs change. A constructor is its
  own module entry with its own visibility, and the access rule (row AC-1,
  reported in S127) already refuses a private entry, so the published side
  may need no new field. `arch` confirms that when the syntax is ruled.
- **What the ruling must also say.** Whether a pattern may name a private
  constructor outside the module, and what an outside `match` on such a type
  must cover.
- **Sequencing.** Independent of every other row. It can follow IV-1 on the
  frontend and typecheck surfaces.

### 2.4 ACT-1120: a primitive that orders strings

- **If accepted.** One declaration row in `cranelisp-primitives` and its
  function beside `str-eq`; no Rust item on any baseline. Comparing the
  UTF-8 bytes orders by scalar value, so no decoding entry is needed.
  Typecheck's fixture seed and appendix A follow.
- **Owes a cache step:** a new row can move primitives' slot assignments.
- **Sequencing.** Before the `stdlib/` wave, which would implement
  `Ord String` over it.

### 2.5 ACT-1009: restoring a last known good state

- **A capability, not a defect.** The action says no command spelling or
  snapshot is approved.
- **If the contract restores one module from what the session still holds,**
  the binary only. If it needs a prior published generation that the
  [symbol-table lifecycle](../design/arch/symbol-table-lifecycle.md) does not
  retain, that is a types lifecycle operation and returns to `arch`.
- **Sequencing.** A ruling can be recorded without a build. A build belongs
  after the `src/` defect wave, on the same surface.

### 2.6 ACT-0972: the rest marker's representation

This action is addressed to `arch`; this is its assessment.

- **Today.** The reader emits `SexpSym("&rest")` for either spelling
  (`crates/cranelisp-frontend/src/reader.rs::read_ampersand`).
  `defmacro.rs` recognises a parameter by stripping the `&` prefix.
- **A structural node** would follow
  [the annotation node](../design/arch/annotated-sexp-node.md):
  - types: `Sexp` gains a case; the marshal tags gain one, appended, so
    existing tags keep their values;
  - the seeded `Sexp` type gains a constructor, whose name and payload are the
    user's to rule;
  - intrinsics: the release walk and its balance check gain an arm;
  - frontend: the reader, quasiquote, `defmacro` parameter parsing;
  - the binary: the marshaller, pretty-printer, expander and formatter;
  - `CACHE_SCHEMA_VERSION` +1. No `ABI_VERSION` step: a platform does not see
    `Sexp`.
- **Compatibility.** A macro that inspects `(SexpSym "&rest")` stops matching.
  A macro that matches `Sexp` exhaustively gains a case. The nine `&rest`
  parameters in `stdlib/` are unaffected.
- **Size.** The annotation node is named in 21 source files outside tests,
  across five crates. This is the same migration.
- **Recommendation.** The user may rule the representation now. `arch`
  recommends the build stays outside S130 (§6).

## 3. The rows

| Row | Crate | Change | Baseline expected | State |
|---|---|---|---|---|
| IV-1 | types | The trait head, the written bound, the bound type variable, the resolved bound, the impl's published binding, the method's receiver; `ConstrainedMeta` leaves (§3.1). `CACHE_SCHEMA_VERSION` +1 | types: 19 added, 4 removed, 7 changed; every other baseline +0 | **Built on decision D1; exact lines fixed** in Phase 3 |
| EL-1 | types | `ErrorLocation` holds its span inline and its four optional facts behind one private boxed value; they are read and set through methods (§3.2) | types: −4, and one line a method; exact in the types step | **Approved.** Measured in Phase 3: `CranelispError` 224 → 112 bytes, under the lint's 128 |
| LH-1 | platform | `extract_layout_hash` matches the marker only at the start of a line (§3.3). A change of meaning | platform +0 | **Approved** |
| CE-1 | backend | `CompilationError` loses its `From` conversion and its `Display` and `Error` impls; `CodegenFailed` carries its `CallableTarget`; the binary renders at one function (§3.4) | backend: 5 items removed, 2 fields replaced by 1 | **Approved as amended** in Phase 3. **Not built in S130** (user ruling, 2026-12-13, §6); it stays approved for the sprint that builds FIXME 0915's projection |
| DG-1 | intrinsics, with backend as the caller | One catalog entry, `runtime/drain_discharge`: the per-thread release drain (§3.5). `CACHE_SCHEMA_VERSION` +1 | every baseline +0; the catalog's name set +1 | **Approved** in Phase 3 |
| R18-1 | types | No production build fabricates a node type: each synthesised body carries its declaration's types and is built by the strict builder; `MonoExpr::synthetic_local_from_expr` leaves (§3.5) | types −1 | **Approved** in Phase 3 after the measurement. **Built in S130**, in the types step (user ruling, 2026-12-13, §6) |
| MC-1 | types, typecheck | The exhaustion names the table key whose mint failed, and travels as its own error kind from the mint to the report (§3.8) | types +4; typecheck +1 | **Approved** in Phase 3 |
| TS-1 | types | A retired slot is not persisted: it lasts for its table, not for its file (§2.2) | every baseline +0; `CACHE_SCHEMA_VERSION` +1, in the step IV-1 takes | **Built on the user's decision** ("build now", 2026-12-13); measured in Phase 3. Its tests are in [the public-API record](../design/arch/interfaces.md#a-retired-slot-is-not-persisted-row-ts-1) |
| RT-1 | types | `publish_staged` admits a re-established trait: a method record of the same language type and a trait record with the same visibility and methods replace the live ones (§3.9). A change of meaning | every baseline +0 | **Approved** in Phase 3 |
| MP-1 | the binary | A child declaration installs no short name: the two child-alias writers and the spec resolver's child reading go (§3.10). `CACHE_SCHEMA_VERSION` +1, in a step the wave already takes | every baseline +0 | **Re-sized** on the user's ruling "D" (2026-12-14): no public line |
| MP-1a | types | `resolve_module_by_name_chain` leaves the surface: it reads a bare name as a child first, and `/exports`, its one consumer, reads the typed path (§3.10) | types −1 | **Approved** in Phase 3 |
| MP-1b | types | `ModuleReference::read`: the one reading of a written module path's spelling, `super` included (§3.10) | types +2 | **Approved** in Phase 3, amended by MP-1c and MP-1d |
| MP-1c | types | `ModuleReference { Parent, Path }`; `ImportSpec` and `ExportSpec` hold it in place of `module_path`, so a `super` import is not read through an alias and is saved as `super` (§3.10). One `CACHE_SCHEMA_VERSION` step, on IV-1's | types +3, 2 changed | **Approved** in Phase 3 |
| MH-1 | types | A macro template's references bind where the macro is defined (rulings "Q57. B" and "B" on the carrier): `ReferenceScope` on `Sexp::Symbol`, `Expr::Var`, `SymbolRef`, `TypeRef` and `TraitRef`; typecheck reads a scoped reference in its module (§3.11). The cache step is IV-1's | types +7, 4 changed | **Approved** in Phase 3 on the user's ruling |
| MH-1b | types | `MonoExpr::Var::name` is removed: after typecheck a variable is local or global by its `VarRef` alone, in typecheck's ownership walkers and the backend (§3.11). The cache step is IV-1's | types −1 | **Approved** in Phase 3 |
| MH-1a | frontend | `is_syntax_head` | none | **Withdrawn** in Phase 3: the carrier needs no syntax test in the binary |
| MP-1d | types | `substitute_module_alias` reads `super` as the referring module's parent and answers `Option`: no module in a top-level module. `ResolveError::NoParentModule` (§3.10). The cache step is MP-1's | types +4, 1 changed | **Approved** in Phase 3, revised on `spec`'s reading |

### 3.1 Row IV-1: the impl-fixed trait variable

**Built on the user's decision D1 (2026-12-13). Exact lines fixed by `arch` in
Phase 3**, from `design`(typecheck)'s design
([traits §3.3](../design/typecheck/traits.md#33-the-impl-fixed-binding-and-bounds-with-an-argument-row-iv-1))
and the ruling "A" on ACT-0985. The lines, each carrier's rule, the frontend's
part and the types step are in
[the public-API record](../design/arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1).
This section holds the decisions behind them.

**The shape.**

1. **The head is a closed sum.** `TraitHead { Plain, Constructor(Symbol),
   ImplFixed(Symbol) }` replaces `type_params` on `TraitDecl` and
   `TraitDeclInfo`. The list held at most one element and could not tell a
   constructor variable from an impl-fixed one
   ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md)).
2. **A written bound carries its arguments.** `BoundRef { trait_ref, args }`,
   held by a parameter's stacked run, by a bound type variable in a type
   position and by an impl target's bound variable.
3. **A resolved bound carries its binding.** `Scheme.constraints` holds
   `TraitBound { trait_name, binding: Option<Type> }`. A binding shares type
   variables with the scheme's type, which is the equation spec §3.4 and §7.8
   require generalisation and instantiation to keep.
4. **An impl publishes its binding once**, as `ImplBinding` on its
   `WrittenTraitImpl`. `ImplShell` holds none.
5. **A trait method's record names its receiver.**
6. **`ConstrainedMeta` leaves.**

**`design`(typecheck)'s four questions.**

1. **Remove `ConstrainedMeta`: yes.**
   - Read in source: the three writers (`program/finalize.rs` twice,
     `traits/impl_check.rs`) each clone `scheme.constraints` into it, and the
     two production readers (`infer.rs`, `program/register.rs`) match the
     variant with `_`. It is a fifth carrier of the bound
     ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
   - `TemplateKind::Constrained` becomes a unit variant. The variant itself
     also restates the scheme, but it has readers; only the copy leaves.
2. **The receiver is recorded, behind a checked constructor.** The field is
   private; the lines, the three answers and the grade are in
   [the receiver is recorded](../design/arch/interfaces.md#the-receiver-is-recorded-not-derived-at-each-call).
   - `self_binding` takes the receiver to be the one variable bound by the
     method's own trait and returns `None` for two
     (`traits/dispatch.rs`). Under ruling "A", `(eq-with [:Eq2 y x] Bool)`
     has two, so the call would never dispatch.
   - Registration mints the receiver variable and is the one place that knows
     it. Deriving it again at each dispatch, from the declaration's first
     `self` position walked in step through the scheme's type, is a second
     derivation of a resolved fact with nothing to compare it against
     ([Principle 24](../design/arch/principles/24-resolve-once.md)).
   - Typecheck is the only reader. The receiver is still a types line, because
     the record is the persisted carrier and typecheck keeps no table of its
     own across sessions.
3. **A bound inside a type expression: `TypeExpr::BoundedVar(Vec<BoundRef>,
   Symbol)`.** The cell's claim is not narrowed: REPL §1.4 requires the
   displayed `Fn` type to be accepted as an annotation.
   - Measured at `cacc2f7a`: `:(Fn [:user/Disp a] primitives/Int) f` is a parse
     error, "invalid type expression", at the annotated element. No constrained
     display line is pasteable today, with or without an argument.
   - `Bounds` cannot take the case: its subject is the parameter, which has no
     written type. A second variant names the subject. An optional subject on
     one variant would be a state held by convention.
   - The subject is a type variable, not a type expression. A scheme
     constrains variables only (spec §3.4), and display writes a bound only on
     a variable, so a bound on a named or applied type is not representable.
   - In a type position an annotated form can only be a bound, so a run of one
     is a `BoundedVar` and the type-before-trait order of spec §3.9.3 does
     not arise there.
   - Which positions admit one is typecheck's: a quantified parameter position
     and a value-position annotation do; a `deftype` field, and
     `check_type_expr`, which returns a `Type`, refuse it.
4. **Record-only publication: confirmed. The read is a keyed accessor,**
   `SymbolTable::written_trait_impl(&self, &FQTypeName, &FQTraitName)`.
   - A find over the public list would repeat the key comparison at each
     reader; `module.rs` already writes it three times. One accessor keeps
     `trait_impl_key` the one key
     ([Principle 02](../design/arch/principles/02-narrow-interfaces.md)).
   - Two changes to the lines the design proposed:
     - *`WrittenTraitImpl::new` keeps its six parameters* and leaves the
       binding `None`. Typecheck builds the record at preparation and stages
       the shell from it (`stage_trait_impl_shell(&WrittenTraitImpl)`) before
       any body is checked, so a constructor parameter would have to be given
       a value that is not yet known. Typecheck sets the field on its own
       record at the settlement point, before the one upsert. Staging reads
       only the shell's four fields. The fixture call sites in the binary
       (`src/save.rs`, `src/repl/mod.rs`) and in tests do not change.
     - *`ImplBinding::new` returns `Option<Self>`*, with no error type. It
       has one refusal, and typecheck reports it with facts the error could
       not hold: the trait, the target and the binder.

**The binder in a same-name `deftrait`** (`design`(int)'s return, band §9.4
and §11; decided 2026-12-13).

- *The return.* The record said `TraitHead` equality includes the binder's
  spelling. Language §7.1.6 and REPL §18.6 compare interfaces up to renaming
  of bound variables, so a probe that compared heads with `==` would refuse
  `(deftrait (Lookup [b]) …)` after `(deftrait (Lookup [a]) …)`.
- *Read in source.* Today's probe, `traits/type_resolve.rs::trait_decl_matches`,
  compares `type_params` by spelling, method names and parameter counts. It
  already refuses a renamed constructor variable and accepts a changed
  parameter type; §7.1.6 has no cell. Neither `TraitDecl` nor `TraitDeclInfo`
  derives `PartialEq`, and no production site compares two heads otherwise.
- *Decision: the line set does not change, and the comparison is typecheck's
  interior.* `TraitHead` states what was written, as the rest of the syntax
  tree does, and the binder's name is needed for scoping and display. What
  §18.6 compares is the head's role and each method's scheme under one
  renaming, bindings included; the scheme already holds where the binder
  stands. A head with the binder erased or numbered would make the tree
  decide an equivalence it does not own.
- *One change to the carrier, outside the baseline:* `TraitHead` derives no
  `PartialEq`, so the wrong comparison does not compile
  ([Principle 18](../design/arch/principles/18-enforce-invariants-structurally.md)).
  Derived impls are not baseline lines; the counts stand at 19, 4 and 7.
- *The binary compares no head.* The handoff line "the redefinition
  comparison includes a head's binder" is withdrawn in the record.
- *For `design`(typecheck):* traits §3.3.1 *Identity* reads "compares heads,
  binder included". It should state the comparison above: role by variant,
  methods by scheme equivalence with bindings, for all three heads. The
  types crate offers it neither publicly: its comparison up to renaming is
  private, and `install_trait_method` accepts a second record only when it is
  identical, docstring and variable numbers included. A design that needs a
  types line for the comparison, or for the documentation update §18.6
  allows, returns to `arch`; none is approved.
- *For `qa`:* §7.1.6 and §18.6 stay uncovered. A renamed binder accepted and
  a moved binder refused are the discriminating pair.

**What differs from the shape the user saw at D1.**

| D1 shape | Now | Why |
|---|---|---|
| `BoundRef { trait_ref, arg: Option<Box<TypeExpr>> }` | `args: Vec<TypeExpr>` | The single annotation `:(Lookup Int String) s` reaches typecheck as `Applied` with its arguments as written, so typecheck judges the count there whatever `BoundRef` holds. An optional argument would add a second judge, in the frontend, with its own message |
| The binding on `ImplShell` and `WrittenTraitImpl`, or derived | On `WrittenTraitImpl` only | The shell is staged before the binding settles; a derivation is total only if every impl-fixed trait names its binder in a method signature, which the spec does not require |
| Four carriers | `BoundedVar`, `TraitImpl::type_constraints`, the receiver, the accessor and the removal of `ConstrainedMeta` are added | Questions 1 to 4, and one conversion in the frontend so that no site drops a written argument: today `(impl X (Box :(Lookup Int) t))` loses `Int` in `type_expr_to_trait_ref` |
| About 8 added, 4 changed | 19 added, 4 removed, 7 changed | The above |

**The three questions.**

| Module | Bounded context | Simple API | Strongly typed |
|---|---|---|---|
| types, the syntax tree (`TraitHead`, `BoundRef`, `Bounds`, `BoundedVar`, `type_constraints`) | Yes. The tree still states what was written and decides nothing | Yes. One head and one written bound, in place of a list, a convention and a dropped argument | Yes. A head has one kind; a bound type variable's subject is a variable. A bound's argument count is as written, as an applied type's is, and typecheck judges it once |
| types, the scheme (`TraitBound`) | Yes | Yes. One map, as before | **Stated, not represented:** a binding is present exactly for an impl-fixed trait. The rule spans the bound and the trait's record. The user saw this at D1 |
| types, the lifecycle records (`TraitMethodRecord`, `TemplateKind`) | Yes. The receiver is declaration metadata, set by the record's one producer | Yes. A copy leaves; one accessor arrives | Yes. A record whose receiver its scheme does not quantify and bound by the record's trait is not built or restored ([the receiver is recorded](../design/arch/interfaces.md#the-receiver-is-recorded-not-derived-at-each-call)) |
| types, the symbol table (`WrittenTraitImpl`, `ImplBinding`, the accessor) | Yes. The record stays the one persistence authority for an impl ([trait-implementation persistence](../design/arch/trait-impl-cache-carrier.md)) | Yes. One keyed read | Yes for `ImplBinding`: a binding with a variable outside its target cannot be built or restored. The binding's presence on the record follows the rule stated for `TraitBound` |
| frontend | Yes. It reshapes and refuses by grammar; it resolves nothing | Yes. +0; `parse_type_expr` accepts a bound type variable | Yes |
| typecheck | Yes | Yes. +0; `check_type_expr` refuses a bound type variable | Yes |
| backend, the binary | Yes | Yes. +0 | Yes |

No module's intent changes. The one answer that is not a plain yes, the
binding's presence, is for the user (§7).

**Measured in Phase 3.** Three REPL probes against the compiler built from
`cacc2f7a`, run from a scratch directory with no prelude change.

- `:(Fn [:user/Disp a] primitives/Int) f` is refused by the parser (question
  3).
- **The pasteable cell has a second obstacle that no line of this row
  removes.** `:(Fn [a] a) id`, the REPL's own display of `(defn id [x] x)`
  entered back, is refused as an ambiguous type (spec §3.11), and so is
  `:(Fn [a] primitives/Int) disp` for a trait method `disp`.
  `impl_fixed_display_pasteable` requires its annotated `contains?` line to
  produce no error. With `BoundedVar` built, that line still reaches the
  ambiguity refusal unless an annotated name whose type stays polymorphic
  takes the display disposition of spec §3.11.2. That is typecheck's and the
  binary's interior. Attribution is `qa`'s.
- Display writes a bound only on a variable that is itself a parameter.
  `(defn lift [g x] (fmap g x))` displays `(Fn [(Fn [a] b) (c a)] (c b))` with
  no `Functor`. A lead for `qa`; not this row's.

**Persistence and ABI.** `CACHE_SCHEMA_VERSION` +1, once, in the backend's
step. No ABI effect. Backend +0 is confirmed in source: its one production
site (`compiler/extern_call.rs`) builds an empty map.

### 3.2 Row EL-1: the error location

- **Read in source.** Typecheck returns `Result<_, CranelispError>` from 165
  functions outside tests, and `CranelispError` is types'. Its common variant
  is a `String` and an `ErrorLocation`, and `ErrorLocation` holds a span and
  four optional owned values inline. Backend and frontend silence the same
  lint for the whole crate; the backend's comment counts 126 sites.
- **The delta.** `ErrorLocation.span` stays public. `file`, `fq`, `line_col`
  and `context` leave the public surface and sit behind one private boxed
  optional. Each gains a reading method, and a setting method where a writer
  exists. The three constructors are unchanged.
- **Consumers.** About 26 uses of the four fields across the crates, by a
  search on the usual binding names; seven are writes, three of those in
  tests. No struct literal exists outside types, because the type is
  `#[non_exhaustive]`.
- **Why here and not in typecheck.** Boxing inside typecheck would wrap a
  types value at 165 signatures, which is the wrapping the
  [arch contract](../.agents/skills/arch/SKILL.md) calls a facade defect. One
  change at the owner serves four crates.
- **Three answers: yes.** The location keeps its owner and its meaning; one
  path reads each fact; no state is added or lost.
- **Measured in Phase 3: the row clears the lint, and no extension is
  needed.** A scratch crate that depends on types at `cacc2f7a` printed
  `size_of` for the source types and for replicas of this row's shape with
  row MC-1's variant, and clippy 0.1.99 ran on functions returning each.

  | Type, bytes | At `cacc2f7a` | With EL-1 and MC-1 |
  |---|---|---|
  | `ErrorLocation` | 128 | 16 |
  | A message variant (`TypeError` and its four siblings) | 152 | 40 |
  | `ModuleCapacity` (`GotExhausted` 24 → 48 with `definition`) | 176 without EL-1 | 64 |
  | `PlatformError`, set by `LayoutHashMismatch` | 224 | 112 |
  | `CranelispError` | 224 | 112 |
  | typecheck's `CheckError`, with row MC-1's arm | 152 | 56 |

  - *The lint today.* `cargo clippy -p cranelisp-typecheck` reports 164
    `result_large_err`: 159 on `CranelispError` (141 signatures and 18
    closures) and 5 on `CheckError`. No other error type is named.
  - *The lint after.* Clippy is silent on the 112-byte and 56-byte replicas
    and fires on the 224-byte and 152-byte originals. Its limit is 128.
    `LifecycleError` (56), `ResolveError` (88) and `ViewBuildError` (32) are
    under it now and do not grow past it.
  - *`Platform` sets the size.* Its largest variant is a path, three strings
    and the location. One more string-sized field there reaches 136 and
    brings the lint back in four crates. Boxing `Platform` would give 64; it
    is not needed and the row is not widened
    ([Principle 06](../design/arch/principles/06-complexity-has-a-budget.md)).
    *Falsifier:* clippy reports `result_large_err` on typecheck again. No
    gate runs clippy, so this is asserted until one does; `qa` decides
    whether a gate is owed.
  - *MC-1 alone does not change the result.* Without EL-1 the new variant is
    176 bytes, under `Platform`'s 224.
  - *No persisted shape holds an `ErrorLocation`.* Its holders are
    `CranelispError`, `PlatformError`, the backend's `CompilationError` and
    typecheck's `CheckError`; none derives `Serialize` and no code
    serialises one. No cache step.
  - The replicas model the row's layout; the source types' sizes are read
    again in the types step, by the same probe.
- **Follows.** With the row in source, backend and frontend can drop their
  crate-wide allowances. That is each crate's own change and is not required
  by ACT-1135.

### 3.3 Row LH-1: the layout-hash header

- **The rule.** The header is the first line of the artifact that begins
  with `;; layout-hash:`, at the line's first byte. The marker elsewhere in a
  line is the author's text.
- **A preamble line that begins with the marker is the header.** The author
  owns the preamble and must not begin a line with it; the regeneration
  recipe already replaces "from its `;; layout-hash:` line to the end".
- **Unchanged.** Every artifact the generator writes, since it writes the
  header at a line's start. No signature, no `ABI_VERSION` step, no schema
  regeneration; the exported symbol's bytes are the same for all three
  in-repo schemas.
- **Three answers: yes.** It narrows a match to what the contract already
  said. It is not escalated: no well-formed artifact reads differently.
- **Evidence.** The module cell
  `extract_layout_hash_ignores_marker_quoted_mid_line_in_preamble` turns
  green. `dev` adds the two cases the cells left open for this ruling: a line
  that begins with the marker is the header, and an indented marker is not.
- `arch` writes the rule into
  [platform interface §5.5.4](../design/arch/platform-interface.md#554-the-layout-hash--bind-the-artifact-to-the-live-tables)
  with the source change.

### 3.4 Row CE-1: the codegen subject

**Not built in S130.** The user ruled on 2026-12-13, verbatim: "Q7 B". The
fix is left, and reopened if a program ever shows the fault. `qa` found no
public trigger
([S130 evidence delta §3.7](../tests/plan/s130-evidence-delta.md#37-fixme-0915-no-user-visible-trigger-found)).
The row below stays approved and designed for the sprint that builds it;
S130's backend and binary steps exclude it and its baseline effect.
[FIXME 0915](../design/arch/fixmes/0915-codegen-diagnostic-exposes-mangled-doubled-internal-subjects.md)
holds the carry and its trigger.

Amended in Phase 3 on `design`(backend)'s return
([release contract §7.2.2](../design/backend/non-concrete-release-contract.md#722-the-outward-conversion-leaves-row-ce-1-designed-carried-on-fixme-0915)).
The Phase 2 text held two errors, corrected here.

**Read in source at `cacc2f7a`.**

- The backend's public entries return the typed `CompilationError`.
  `CodegenFailed` holds `module` and `symbol`; the symbol is the failing
  `Defn`'s name, which `callable_target_label` (`lib.rs`) builds from the
  `CallableTarget` the entry was given. It is a binding's table key, or a
  generated `owner$overload-arm$n` or `owner$macro-clause$n`.
- The entry refuses a target whose owner's module is not the compiled module
  (`collect_compile_targets`), so `module` repeats the target's own module.
- **No production backend site uses the `From` conversion.** Its users in
  the crate are test code: two rows of `module_assembly_tests.rs` and, by
  the design's reading, the fixture runner. The Phase 2 row said
  the backend keeps a private conversion for a cache writer and link sites;
  neither exists.
- **The binary reaches the error's text by two paths, not one.** Three sites
  convert through `From`: `src/worker.rs::inline_jit_codegen_for_names`,
  `src/worker.rs::compile_and_publish_prepared` and
  `src/trace_recompile.rs::compile_from_view`. Three render through
  `Display`: `src/session_v4/nice_worker.rs::emit_object`,
  `src/exe.rs::write_release_object` and
  `src/platform/releases.rs::register_releases`. `/disasm` discards the
  error. The Phase 2 text said six sites convert through `From`.
- Removing `From` alone therefore leaves the object pass able to print an
  unprojected subject, and it compiles.

**The delta.**

1. `impl From<CompilationError> for CranelispError` goes. The backend keeps
   no conversion.
2. `impl Display` and `impl Error` for `CompilationError` go. The type is
   data; its one renderer is the binary's
   ([int §9](../design/int/int.md#9-error-formatting-decisions-39--42),
   Decision 39).
3. `CodegenFailed { module, symbol, cause, location }` becomes
   `CodegenFailed { target: CallableTarget, cause, location }`. The backend
   stores the target it was given and builds no label for the error.
4. `SymbolNotCompilable`, `ModuleFailed`, `LinkerError` and
   `#[non_exhaustive]` are unchanged.

**Consumers.**

| Surface | Change |
|---|---|
| backend | The three impls and the two fields go. Its test rows read fields in place of a rendering; the fixture runner maps the typed error explicitly |
| the binary | One function takes a `CompilationError` and the tables the failed compile ran against, and returns the `CranelispError`. All six sites call it. It writes Rule 1's one located prefix and Rule 3's sentence. `src/worker/tests.rs` reads `target` |
| types | None. A new consumer edge: the binary reads `CallableArm::template_owner()` (row B16), which only the backend reads today |

**Persistence and ABI.** None. Nothing emitted or persisted changes.

**Baseline.** Backend only. Five items removed: the `From` impl and its
function, the `Display` impl and its function, the `Error` impl. Two fields
replaced by one. The generated file lists `CompilationError` under two
paths, so it shows 14 lines removed and 2 added.

**`design`(backend)'s three questions.**

- **Does the backend keep a private conversion?** No. The row is corrected.
- **Should `CodegenFailed` carry the typed `CallableTarget`?** Yes. A
  `symbol` that is a key, an arm label or a clause label makes the reader
  work out which it holds, and the only way is to parse the label
  ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md)).
  The target replaces both fields, since its owner names the module
  ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
- **Is the keyed `template_owner()` read admissible under int §9.1
  statement 1?** Yes, on four conditions. Statement 1 forbids resolving a
  spelling and re-deriving the mangle. This read does neither: it returns a
  link recorded when the instance was minted
  ([Principle 24](../design/arch/principles/24-resolve-once.md)).
  1. The key is the error's own `CallableTarget`, through
     `SymbolTable::callable_target`. No key is built from text.
  2. The table is the one the failed compile ran against. A failed turn
     discards its staged tables, so the read happens in the conversion and
     cannot wait for `format_error`.
  3. A missing entry, or an arm that is not an instance, presents the
     target's own owner. There is no fallback that parses.
  4. Statement 3's labelled secondary spelling comes from the same target.

**For `design`(int), through `sprint`.** `arch` does not edit `design/int/`.

- Statement 2 places the projection at `format_error`. Condition 2 moves it
  to the conversion, which is still one function called once for each error.
- §9.1's as-built note declines re-composing the message in the binary as a
  second renderer. With `Display` gone the binary's is the only renderer.
- The projection needs no types item, so CE-1 does not return to `arch` on
  that ground.
- Recognising the entered form's wrapper stays the binary's: it names the
  wrapper (`crates/cranelisp-types/src/resolve.rs::EXPRESSION_WRAPPER`) and builds its target.

**`design`(backend) has aligned.** Release contract §7.2.2 states the
amended row, and FIXME 0915's note no longer claims a types change.

**Declined.**

- A subject field or a new case on `CranelispError`: it copies a backend
  fact into the shared error for one consumer that can read the original.
- Keeping `Display` and migrating the three sites by convention: the next
  `{e}` at a compile call would print the internal subject, as three do now.
- Removing `#[non_exhaustive]`, so a new variant breaks the binary's match.
  It reverses Decision 37 for every backend error and is a larger change.
  The binary's function carries the wildcard arm the attribute requires.

**The three questions.**

| Module | Bounded context | Simple API | Strongly typed |
|---|---|---|---|
| backend | Yes. The error stays the backend's and states what failed; presentation leaves for the context that owns it | Yes. The consumer reads the target it passed in; no label, no second path to text | Yes. One typed identity replaces a symbol with three meanings and a module that repeated it |
| the binary | Yes | Yes. One conversion | Yes |

**Grade.** Structural, to this limit: no `From` and no `Display` exist, so
the binary's function is the only way to text other than `Debug`. A `{:?}`
in a user-facing message is `review`'s to refuse.

### 3.5 Rows DG-1 and R18-1

#### Row DG-1: release at any depth

Approved in Phase 3 on `design`(backend)'s
[drain design](../design/backend/transitive-drop-glue.md#35-release-at-any-depth-the-drain-row-dg-1).

**The delta.** `cranelisp-intrinsics` gains one emitted-call entry.

```rust
// crates/cranelisp-intrinsics/src/drop.rs
#[unsafe(export_name = "runtime/drain_discharge")]
pub(crate) extern "C" fn drain_discharge(block: i64, discharge: extern "C" fn(i64))
```

- One catalog row, `"runtime/drain_discharge"`, with classes
  `(Word, Word)` and no result, derived from that pointer type.
- The function is `pub(crate)`, as `free_io_node` is: emitted code reaches
  it by name, and no crate calls it by path.
- `block` is the word the entry hands to `discharge`, and nothing else: the
  entry reads no field, tag or count through it. What the word addresses is
  the pair's own contract, set by the site that builds the pair.
  - An emitted caller passes a zero-count block's base, as the other
    teardown tails take it. That is the backend's obligation and is
    unchanged.
  - A caller inside intrinsics may pass another word its own discharge
    owns (addition 3).
- `discharge` is a typed function pointer, so the runtime calls it without a
  cast.
- The name is fixed here because three places must agree on it. A different
  name returns as a one-line amendment before the build.

**What the entry promises.** The six properties of the design's
[§3.5.1 table](../design/backend/transitive-drop-glue.md#351-the-shape)
are the contract, with three additions:

1. **Reentry is unconditional.** A call made while this thread's drain is
   active records and returns, whatever made it: generated glue, a runtime
   teardown, or platform code releasing through a host callback. The
   design's sentence about what a discharge runs explains why a drain never
   yields; it is not a condition on callers.
2. **Callable whenever the runtime can release a value on the thread,**
   thread teardown included. If the record is unavailable the entry runs the
   discharge directly; it does not panic.
3. **Rust-path callers are admitted.** A caller inside intrinsics may hand
   the record a pair of its own.
   - A runtime walk hands its own zero-count block and its own teardown
     tail. `free_io_node` already has a discharge's type and contract.
   - The host's `release` callback hands a boxed owner of its code
     retention with a private discharge
     ([platform host §4](../design/intrinsics/platform-host.md#4-the-release-callback-entered-at-zero)).
     The word is not a heap block. The callback relies on the order
     guarantee: its retention is recorded before the release's pair, so it
     is discharged after everything that release records.

The entry's guarantees are stated over pairs, so they hold for every caller
alike: each recorded pair's discharge runs exactly once with its word, on
the recording thread, before the outermost drain returns, last recorded
first. "A zero-count block" describes what an emitted caller and a runtime
walk pass. It is not a condition the entry checks or relies on.

**Producers and consumers.**

| Surface | Change |
|---|---|
| intrinsics | The entry, its per-thread record, its catalog row, and the name in the catalog's `EXPECTED_NAMES`. The `release` callback (`platform_host.rs`) calls the entry by path, in the same change-set |
| backend | Imports the entry with the other intrinsics; its JIT construction and cache load register every catalog row already (`jit.rs`). `drop<T>` of a deferring shape and the closure free path call it; `discharge<T>` and the closure discharge are local functions. `CACHE_SCHEMA_VERSION` +1 |
| types, primitives, platform, the binary, exe-bundle | None |

**`ABI_VERSION`: no step, confirmed.** Neither bump rule of
`crates/cranelisp-platform/src/lib.rs` applies: no `HostCallbacks`,
`PlatformFn` or `PlatformManifest` field, and no layout or constant a
platform compiles in. A platform reaches glue through the host's `release`
callback, whose contract is unchanged. No schema is regenerated.

**`CACHE_SCHEMA_VERSION`: +1,** in the backend change-set. A cached object
holds glue that recurses, and would restore with the defect. No persisted
shape changes.

**Baseline.** Every crate +0. The checkpoint evidence is the catalog's name
set, +1, and the backend's import of it.

**Order.** Intrinsics first, then the backend, each buildable alone: an
uncalled catalog row is registered and inert. The intrinsics step carries
an executing test of the entry in the same change-set.

**The catalog's admission rule is met by the backend's emitting site.** The
[intrinsics table §3](../design/intrinsics/intrinsics-table.md#3-contents)
admits a row only with an emitting site and a module test.

- The emitting site is the backend's glue, built under this row in the same
  language phase. The rule is judged where the row is reported, at the
  Phase 5 checkpoint, not at the intrinsics commit.
- The release callback's Rust use is not an emitting site and does not
  count toward the rule: the table excludes Rust-path operations. It and
  the module rows are what make the intrinsics step a landed change with a
  consumer and executing evidence before the backend follows.
- If the backend step leaves S130, the catalog row, the export and the
  callback's hand-off leave with it
  ([Principle 08](../design/arch/principles/08-no-interim-implementations.md)).
  With no emitted caller nothing defers, so the hand-off has no purpose.

**The three questions.**

| Module | Bounded context | Simple API | Strongly typed |
|---|---|---|---|
| intrinsics | Yes. Per-thread release state is the runtime's, beside reference counting and the teardown tails ([bounded contexts §4b](../design/arch/bounded-contexts.md#4b-intrinsics--cratescranelisp-intrinsics)). The type's field knowledge stays in the backend's glue, so invariant 16 holds: the drain reads no field and no tag | Yes. One entry and one path to deferral. The `Sexp` walk keeps its private work list, which holds typed items the drain could not | Yes, as far as a C ABI states it. That a word is paired with the discharge that owns it is not representable here; one site builds each pair, as the backend builds the element glue passed to `runtime/vec_drop_counted`, and the release callback's pair is private to its function |
| backend | Yes | Yes. `drop<T>(owned_word)` is unchanged for every caller | Yes |

Not escalated: each answer is yes and no module's intent changes.

**Why a new entry earns its place.** The failure is a process that dies
releasing a value the language places no depth limit on; a list of 10^6
cells does it today. No existing boundary can carry the fix. Generated code
has no per-thread state under the JIT, a dying block has one free word where
a pending entry needs two, and a loop on the last field leaves trees, mutual
recursion and closure chains.

**Scope: the boundary is right for the build, and the entry covers all
three chains.**

- **Built in S130:** the two chains the backend discharges, an ADT field and
  a closure's captures.
- **Not built by the backend, by design:** an `IO` chain. Its recursion is
  inside `consume_io_tree` and `consume_closure`, which are intrinsics'.
  Deferring the node from generated glue would not reach it.
- **The entry is sufficient for it.** Intrinsics can route those two walks'
  last-reference discharges through the same record with no further public
  line, so that work is `design`(intrinsics)'s interior and does not return
  to `arch`.
- **A consequence to state plainly.** Until intrinsics joins, the stack
  bound of §3.5.1 holds for a value with no `IO` node on the chain. A
  closure an `IO` node holds is released by `consume_closure`, which calls
  its envelope directly, so an alternating `IO` and closure chain still
  spends a frame a level.
- **What decides the build.** `qa` allocates the deep `bind` chain cell with
  the others of the design's §3.5.5. If it is red it is a graded intrinsics
  defect under the sprint's exit bar, fixed in the intrinsics step of this
  row. If it is green or not reachable, the walk stays the potential
  extension its design records. `arch` does not widen the sprint on an
  unmeasured failure.

**Architecture carriers that change with the source.** `arch` applies them
in the change-set that builds the entry.

- Bounded contexts §4b: the in-scope list and the teardown row of the
  heap-argument table gain the entry; invariant 16 says the drain defers a
  discharge and reads nothing.
- Safety register R15: its mechanism names the drain, and its grade follows
  the design's §3.5.5 evidence.

**For `design`(backend).** Its §1 says a value whose children can own
further values is handed to the drain. The `IO` shape is not, by its own
§3.5.4. One of the two sentences needs the exception.

#### Row R18-1: the fabricated default (measured; built on decision D4)

**Approved by `arch`, 2026-12-13 (Phase 3),** on three yes answers, under
the public-API gate. **Built in S130, in the types step.** Decision D4 left
the choice to the user after this measurement; the user ruled on 2026-12-13,
verbatim: "Q8 A". Compiler-written constructor and accessor bodies carry
their real types, and the placeholder leaves the production build.

`lenient_from_expr` is `pub(crate)`. Its one production caller is
`MonoExpr::synthetic_local_from_expr`, which four sites call: typecheck's
`adt.rs` for a declared constructor and for an accessor,
`traits/monomorphise.rs` for an instance of either, and `src/bootstrap.rs`
for a seeded type's constructors.

**Measured.**

- *Probe.* A temporary record in the walk's type fallback, and a strict
  `MonoExpr::from_expr` build with empty resolution maps beside each call.
  Reverted; no source is changed.
- *Corpus.* The 41 examples, the exemplar's three stdio entries with
  `stdlib/`, and an eight-form REPL session, each from a cold cache with one
  worker. Not the suite.

| Site | Views | Nodes | Type concrete | Type absent | Type residual | Strict build of the same body |
|---|---|---|---|---|---|---|
| `adt.rs`, constructor | 94 | 157 | 0 | 157 | 0 | refused: not concrete |
| `adt.rs`, accessor | 47 | 141 | 0 | 141 | 0 | refused: not concrete |
| `monomorphise.rs`, instance | 338 | 746 | 746 | 0 | 0 | accepted; view identical |
| `src/bootstrap.rs` | 405 | 1,035 | 0 | 1,035 | 0 | refused: not concrete |

- **No caller passes a residual type.** All 1,333 placeholders fill an
  absent annotation, on a body whose scheme is concrete: each of the three
  declaration sites builds a view only under `scheme.ty.is_concrete()`, and a
  generic declaration installs a template with no view.
- **No backend path reads a view built for a generic template,** because
  none is built. The Phase 2 concern does not arise, and `MonoDefnVariant`
  does not change.
- **The instance site already meets the ruled end state.** It stamps the
  body with the instance's types, and all 338 strict builds equal the
  lenient view. Only one of the 338 is an accessor.
- **The backend reads no placeholder.** With the placeholder changed from
  `Int` to `String` and to a function type, every exit and every line of
  stdout is equal, and so is every emitted function: 801 distinct bodies
  from the examples, compared exactly, and 3,136 from the multi-module runs,
  compared after GOT slot offsets and external-name numbers are normalised.
  Those two also differ between two runs with one placeholder.

**The delta.**

- Each synthesised body carries its declaration's types on its nodes, as an
  instance's already does. Types synthesises a constructor's body
  (`build_adt_entries`) and typecheck an accessor's (`adt.rs`); each holds
  the scheme when it does.
- The four sites build their view with `MonoExpr::from_expr` and empty
  resolution maps. A refusal is a located compiler error, as the instance
  site's origin mismatch is now.
- `MonoExpr::synthetic_local_from_expr` leaves the surface. Its
  synthetic-span assertion is subsumed: the strict builder answers
  `Unresolved` for a real-span reference with no verdict.
- The lenient walk leaves the production build. It stays only behind the
  `test-support` feature, where 21 fixture call sites in the tests of
  backend and the binary reach it.
- **Test callers of the removed builder.** Besides the four production
  sites, test code calls `synthetic_local_from_expr` and stops compiling
  with it: typecheck's `resolve/tests.rs` and
  `program/mono_collect/tests/carriers.rs` (one call each, found by
  `design`(typecheck)), backend's `compiler/census/tests.rs` (two) and
  `compiler/match_codegen/synthetic_scrutinee_tests.rs` (one), and types'
  own `mono_expr/tests.rs` (three, two of them the assertion's tests,
  which leave with it). Each moves in its crate's step, to a stamped body
  under the strict builder or to the `test-support` walk. Baseline −1
  holds: none is a public line.
- **Baseline.** Types −1. Every other baseline +0.
- **Schema and ABI.** No `ABI_VERSION` step. No emitted code changes on the
  measured corpus, so none is owed for emission. A stored constructor body
  gains node types, with no change of shape; the types step states whether a
  restored body is ever built into a view, and the step rides IV-1's
  `CACHE_SCHEMA_VERSION` step if it is built in that migration.
- **The three questions.** *Bounded context:* yes; each producer states the
  types of the body it writes, and no item moves. *Simple API:* yes; one
  view builder replaces two. *Strongly typed:* yes; a node type is known or
  refused, and register row R18's last allowed site leaves production.
- **Grade after the build.** Structural for production: a build without
  `test-support` contains no fabricating function. `qa` decided the census
  (condition 95,
  [S130 evidence delta §6.16](../tests/plan/s130-evidence-delta.md#616-condition-95-c-no-fabricating-walk-in-production-row-r18-1)):
  it excludes the gated walk, holds no allow-list, and reports any ungated
  mention of the walk. That mention matters because the suite's build
  enables `test-support` for the binary under test, so an ungated call
  compiles there. FIXME 0929 closes when the census cell is green.
- **Left after S130.** The test-only walk and its fixture call sites stay.
  Deleting the walk is still the end state
  ([concrete boundary §3.1.1](../design/arch/concrete-boundary-type.md#311-signature-driven-targets)),
  with its owner and trigger there.
- **Residual, asserted.** A residual type at the instance site is a located
  refusal after the build and a silent `Int` today. The corpus shows none in
  746 nodes. *Falsifier:* a program in the suite newly refused as not
  concrete at a synthesised constructor or accessor. The wave's suite run is
  the measurement; such a refusal returns to `arch` before the builder is
  removed
  ([concrete boundary §3.1.2](../design/arch/concrete-boundary-type.md#312-the-s124-close--no-rc-operation-on-a-word-without-a-category),
  no refusal lands on measured traffic).
- **Not measured.** How many backend and binary tests depend on the fixture
  walk's fabricated types. It sizes the deletion of the walk, not this row.
- **Build order.** In the types, typecheck and binary steps of the EL-1 and
  IV-1 migration (§5), so each crate is visited once: types stamps and
  removes the builder; typecheck stamps the accessor and changes three
  calls; the binary changes one.
- **Stale in source.** `lenient_from_expr`'s rustdoc lists generic
  templates, REPL `__expr` and macro-clause bodies as its population. No
  production caller passes one. Corrected in the types step, or by `arch`
  at the next types visit if the row is carried.

### 3.6 Changes with no public item

| Item | Delta | The three questions |
|---|---|---|
| ACT-1117 | The binary stops seeding `primitives/Result`; `stdlib/fn/result.cl` defines it. No path in `crates/` or the test runner reads the type | Yes: the bootstrap seeds only what the compiler itself builds or reads |
| ACT-1112 | The binary's seed and the backend's `Race` arm and `compile_race` go; the library defines `race` over `select` | Yes: one node kind had two entry names |
| ACT-1139 | The platform's identity joins the existing dependency record under the platform's module path. The record is a map from module to key, so no persisted shape changes | Yes, if the identity is computed by the binary from what it loads |

- **ACT-1112's equivalence, read in source.** `compile_race` builds a
  two-element vector and calls the same `compile_select_node`; the runtime
  sees one node kind and has no `race` path. Tie order, a panicking branch
  and cancellation are therefore the node's, for both spellings. This is a
  source reading. The action requires the measurement, and `qa` owns it.
- **ACT-1139's exposure.** `qa` reproduced it and regraded it A in Phase 3:
  after a platform is rebuilt with its declarations in another order, a
  cached importer calls a different effect, silently, under `--run` and in
  the REPL
  ([S130 evidence delta §3.1](../tests/plan/s130-evidence-delta.md#31-act-1139-a-rebuilt-platform-does-not-invalidate-the-cache)).
  The layout-hash gate does not bound it, because slot order is not layout.
  It is fixed in S130 under the exit bar.
- **ACT-1139's identity.** A cached object embeds a platform function's slot,
  so the identity must change when the manifest's names, order or signatures
  change, not only when the schema does. A new platform export would be an
  ABI change and returns to `arch`.
- **ACT-1139 as designed: confirmed, +0 public API** (Phase 3,
  [int §7.6.6](../design/int/int.md#766-platform-members-act-1139)).
  - *The identity* is a fingerprint the binary computes from the facts it
    stages into the `platform.<name>` table, and it is published with that
    table. It reads `OwnedPlatformFnDescriptor`'s fields as `src/platform.rs`
    reads them today. No platform export, no `ABI_VERSION` step and no
    schema regeneration.
  - *The record* stays the binary's private map from module to an opaque
    string (`src/cache/dependency_record.rs`), stored in the manifest's
    existing `dependency_hashes`. No persisted shape changes.
  - *The cache step is owed.* A record written before the change names no
    platform, so it would validate once against a rebuilt library. That is a
    cached artifact wrong to serve, so `CACHE_SCHEMA_VERSION` steps in the
    change-set (§4).
  - *What the key must cover* is what an importer's object embeds: the slot,
    the signature and the scheduling shape. It covers every staged fact, so
    it covers those. A docstring edit also invalidates the importers; that
    cost is accepted in the design and is not an architecture matter.
  - *Three answers: yes.* The binary owns the load and the record; one
    validity query serves every mode; a platform member's key cannot equal a
    source member's.
  - *Platform interface* §2.1's ACT-1139 point and §6.5 are true of the
    delivered compiler today. `arch` rewrites both in the change-set that
    builds this (§9).
- **The rest of `design`(int)'s S130 band is +0 public API: confirmed**
  ([the band](../design/int/s130-src-defects.md) §1 to §4, §6 and §8). The
  registration token, the saved-text value, the per-turn record and the
  import check are private to `src/`; no baselined item names them. §8 is
  row CE-1 as amended and adds no line to it. Only §5 crosses, as row MC-1.
- **Stale comment.** `src/bootstrap.rs` cites
  [test discovery](../design/arch/test-discovery.md) ruling 1 for the
  `Result` seed. That document depends on `Pair` only.

### 3.7 ACT-1142, the linker axis

No row as drafted changes a signature of `SymbolTable`, `SymbolTables`, `View`
or `ResolutionScope`. IV-1 changes records those types hold, not their
signatures. The trigger is not met.

It fires if Phase 3's exact lines for IV-1's fourth part change one of those
signatures. They add one method, `SymbolTable::written_trait_impl`, and change
no existing signature and no consumer's. `arch` reads the trigger as not met;
the reading is the user's to confirm (§7, D5). ACT-1123 needs no fix (§1.4). `arch` then presents
[the S129 subtraction](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#6-audit-r2-the-linker-axis)
as a batch in that change-set.

### 3.8 Row MC-1: the module-capacity diagnostic

**Approved by `arch`, 2026-12-13 (Phase 3).** Not escalated: each answer is
yes and no bounded-context statement changes. It answers
[the `src/` band §5](../design/int/s130-src-defects.md#5-the-module-capacity-diagnostic),
which showed the two cells are not `src/` alone.

- **Need.** The cells require a refusal that states the capacity, is not a
  type error, names no expansion and is located at the first definition past
  the capacity
  ([S127 evidence delta §19.19](../tests/plan/s127-evidence-delta.md#1919-the-capacity-diagnostic-and-the-chain-cost-carried)).
- **Read in source at `cacc2f7a`.**
  - `GotExhausted` (`crates/cranelisp-types/src/module.rs`) holds the module
    only. Types builds it in two private places: the table's allocator, and
    `mint_publication_slot`. Every caller of either has the table key in
    hand.
  - Typecheck's `result::lifecycle_error` turns every `LifecycleError` into
    a `CodegenError` at a synthetic span, and `form.rs::map_cranelisp_error`
    turns that into `CheckError::TypeError`. The kind is lost at the first
    step and renamed at the second.
  - `result::got_exhausted_error` has no caller outside its own test. Its
    rustdoc, which says every allocating caller routes through it, is stale.
  - The binary receives a typed `LifecycleError` at its three publication
    sites and at its own installs (`src/worker.rs`,
    `process_form/macro_clause.rs` and others), and flattens each to text.
  - `CranelispError`'s rendering supplies the kind word the user reads:
    `format_error` in `src/main.rs` prints the error's `Display`.
- **Delta, types.**

  ```rust
  // module.rs: one field added
  pub struct GotExhausted {
      pub module: ModuleFullPath,
      pub definition: Symbol,
  }

  // error.rs: one variant added
  CranelispError::ModuleCapacity {
      exhausted: GotExhausted,
      location: ErrorLocation,
  }
  ```

  - *`definition`* is the key, in `module`'s table, of the callable whose
    slot could not be minted: a declaration's name, the owning declaration's
    name for an overload arm or a macro clause, or the key a constructor, an
    impl method or a minted instance would have been stored under. A consumer
    uses it as a key for a typed read. It does not parse it
    ([Principle 24](../design/arch/principles/24-resolve-once.md)).
  - *`GotExhausted`'s rendering* names the module and the capacity, read
    from `GOT_TABLE_SIZE`. It does not print `definition`, which may be a
    generated key (the fault FIXME 0915 records for codegen).
  - *The variant's rendering* opens with its own kind and never "type
    error". `message()` answers a fixed description, as it does for
    `Platform`; `span()` and `location()` read the field.
  - *The location* is synthetic until the binary locates the refusal, as
    for every lifecycle refusal today.
  - The private mint functions take the key. No public signature of
    `SymbolTable` changes, so ACT-1142 is not triggered (§3.7).
- **Delta, typecheck.**

  ```rust
  CheckError::ModuleCapacity(GotExhausted)
  ```

  - `lifecycle_error` maps a slot exhaustion to
    `CranelispError::ModuleCapacity` and every other refusal as today. No
    call site changes. `map_cranelisp_error` maps it to the new arm.
  - The arm has no location: typecheck does not locate it, so no synthetic
    location crosses the boundary.
  - `got_exhausted_error` and its rustdoc are removed; its test moves to
    `lifecycle_error`.
- **The binary** (no baseline; `design`(int) completes band §5).
  - One private conversion serves `check_error_to_cranelisp_error`, the
    three publication sites and the binary's own installs. Each yields
    `CranelispError::ModuleCapacity`.
  - It locates the refusal from `definition` by typed reads, such as
    `written_origin`, and states its fallback for a key no written form
    defines.
- **Baseline.** Types +4: the field, the variant and its two fields.
  Typecheck +1. Every other baseline +0.
- **Schema and ABI.** None. Neither type is persisted, the accepted programs
  do not change and no emitted code changes.
- **The three questions.**
  - *Bounded context:* yes, for types and typecheck. The mint owns the fact
    of which key it failed for, and the error type owns the kinds of refusal
    a compile reports. No dependency is added. The binary reads both now, and
    does more than forward them: it locates and reports.
  - *Simple API:* yes. One typed path replaces a kind that only its text
    distinguished. The binary uses `definition` as given, as the key type
    `written_origin` already takes.
  - *Strongly typed:* yes. `definition` has one meaning from both mints. The
    typecheck arm cannot hold an unlocated location. The types variant can
    hold a synthetic one, as every variant can; a located-error type would
    be a change to `ErrorLocation` across four crates, and this row does not
    widen to it.
- **Under the user's ruling of S130-Q1 the row holds as stated** (§2.2).
  The floor is in callable symbols and this implementation's limit is in
  slots, so the refusal is still a failed mint and `GotExhausted` is still
  its payload. The row would not hold only if the implementation refused by
  counting symbols, which no change in §2.2 does. Change TS-1 and a larger
  table leave it untouched: the rendering reads the constant.
- **Wording.** `arch` fixes the two renderings in the types step. They
  state the limit in slots, from `GOT_TABLE_SIZE`, because that is what ran
  out; they do not say "definitions", and they do not say "in one session",
  which is false in a batch run and after a restart (§2.2).
- **Residual, asserted.** A failed mint for a key no written form defines,
  such as a minted instance, is located by the binary's fallback and not at
  a definition. The cells do not reach it: their files are plain `defn`s.
  Real modules do: instances are up to 1.3 times the written bindings
  (§2.2), so the last slot goes to a generated key about as often as to a
  written one.
  *Falsifier:* a capacity refusal reported at line 1 or "in expansion of"
  for a module whose last slot went to an instance, a constructor or an impl
  method. `qa` decides whether a cell is owed.
- **Not chosen.**
  - *Typecheck locates at its minting sites.* It has the span at about nine
    of them. The publication leg has no span and needs the key in any case,
    so this would be a second way to locate one refusal.
  - *`CheckError` carries the `CranelispError` whole,* so no kind is renamed
    at `check_forms`. It is the better end state: `map_cranelisp_error`
    already renames `CodegenError` and `ModuleError` to a type error. It
    changes how every such refusal is reported, and the duplicate-impl cells
    pin that report. Reopened by a second kind that must keep its name
    across `check_forms`.
  - *A `CallableTarget` in place of the key.* No consumer needs the arm, and
    written origins are keyed by `Symbol`.
  - *Keeping the codegen kind and a message.* The binary would recognise
    the refusal by its text in order to locate it.
- **Build order.** Serial; the workspace builds after each step, because
  both enums are `#[non_exhaustive]`.
  1. `arch`(types): the field, both mints, the variant and the renderings,
     with a unit row for each mint that the refusal names the key.
  2. `dev`(typecheck): the arm and the two mappers, with a module row that
     a real exhaustion reaches `check_forms`' caller as the arm.
  3. `dev`(`src/`): the conversion and the location. The two cells turn
     green.
- **Returns to `arch` if** the binary cannot locate a written definition
  from its key without parsing it, or the implementation is changed to
  refuse by a count of symbols.

### 3.9 Row RT-1: a re-established trait publishes

**Approved by `arch`, 2026-12-13 (Phase 3).** Not escalated: each answer is
yes and no bounded-context statement changes. It answers
[typecheck's return](../design/typecheck/traits.md#interface-identity)
(*Not designed*), which asked for a public write on the types crate. The
exact rule, the consumers and the tests are in
[the public-API record](../design/arch/interfaces.md#a-re-established-trait-publishes-row-rt-1).

- **Need.** REPL §18.6: an equivalent same-name `deftrait` updates live
  documentation and the template for later default realisations. `qa`
  reproduced both gaps
  ([S130 evidence delta §3.17](../tests/plan/s130-evidence-delta.md#317-a-same-name-deftrait-is-compared-by-method-names-and-arities-only)):
  W4, the old docstrings stay; W5, an impl made after the redeclaration runs
  the old default body, a wrong result
  ([the Q-0020 ruling, A (evidence delta §3.17)](../tests/plan/s130-evidence-delta.md#317-a-same-name-deftrait-is-compared-by-method-names-and-arities-only)).
- **The return's premise holds for one table and not for two.**
  `install_trait_method` and `install_binding` refuse a second, different
  write into the table that holds the trait. A turn does not write that
  table: its cluster is checked into staging, and `publish_staged` writes
  live. The block is publication's collision rule, which admits a method
  record only when identical and refuses a trait record whose methods are
  projected.
- **Decision.** Widen that private rule; add no public item. A staged method
  record replaces a live one of the same language type, and a staged trait
  record replaces a live one with the same visibility and method names.
- **One path fixes both cells.** The template is on the trait's record, and
  an impl clones it when the impl registers. Replacing the record at
  publication changes what later impls clone and leaves each existing impl's
  body alone, as §18.6 requires.
- **Three answers, for `cranelisp-types`.**
  - *Bounded context: yes.* The table already owns what publication may
    replace, and already refuses an in-place type change of a synthesised
    constructor or accessor. No datum changes owner; no dependency or item is
    added ([Principle 02](../design/arch/principles/02-narrow-interfaces.md)).
  - *Simple API: yes.* Re-establishment takes the path every redefinition
    takes, and typecheck authors it with the two calls of a first
    declaration. A setter on the live table would be a second write path
    around staging
    ([Principle 06](../design/arch/principles/06-complexity-has-a-budget.md),
    [Principle 11](../design/arch/principles/11-single-pipeline-mode-parameters.md)).
  - *Strongly typed: yes.* No definition changes. The table refuses a method
    record whose language type differs, at the seam; the rule is measured,
    not represented, as the constructor rule beside it is. No register grade
    drops. That the written signatures agree with the method schemes, and
    that the binder keeps its place across methods, stay typecheck's
    judgement, as at a first declaration.
- **Declined.**
  - *`SymbolTable::reestablish_trait(TraitRecord)` on the live table.* One
    public line, but typecheck holds staging, not live, during a turn, and
    the write would skip the guard and the commit.
  - *Relaxing `install_trait_method` and `install_binding`.* It would let a
    second declaration in one unpublished table replace the first. No
    requirement asks for it: §7.1.6 and §18.6 speak of a committed trait.
  - *Updating the three facts in place and keeping the live schemes.* The
    record's written signatures and its schemes would come from two
    declarations.
- **Residual, stated.** Two equivalent declarations of one trait inside one
  unpublished unit keep the first one's documentation and bodies. Reopened
  by a requirement or a cell for that case.
- **Persistence and ABI.** None of its own (§4).
- **Build order.** `arch`(types), in the migration's types step, with the
  module tests the record names; `dev`(typecheck) stages the equivalent
  declaration; the binary's step verifies the commit and the backing form.
  Cells W4 and W5 are the signal.
- **Not probed.** A restart from the backing file after the redeclaration.
  Section 18.6 lets a restart materialise the latest template for every
  impl; `design`(int) states what the regenerated file holds and `qa`
  decides whether a cell is owed.

### 3.10 Row MP-1: module-path ambiguity

**Re-sized by `arch`, 2026-12-14 (Phase 3), on the user's ruling that
replaces "Q51 C"**, verbatim: "D". A child declaration installs no short
name. Every written module path starts at the top level; a child is reached
by its full path or by an alias the writer declares; `super` stays the
parent. `spec` is transcribing it; this section is sized from the ruling as
`sprint` relayed it and returns here if the transcription differs.

**Result: row MP-1 has no public line, and the compiler change is a
removal.** Row MP-1a stands. Everything this section sized under the two
earlier readings is withdrawn: the contest carrier, the fallible walk, the
declaration refusal, its record fact, the library renames and the breadth
of the rule. None reached source.

**Read in source at `cacc2f7a` plus the Phase 3 tree.** A child's short
name existed in four places, all in the binary. Wave 3b removed all four;
each bullet states the reading and then current source.

- *The alias map.* `(mod q)` in `M` wrote the entry `M.q` → `M.q` through a
  fresh-route writer in `src/process_form/dependency.rs` and a submodule
  loop in the restore route. `substitute_module_alias` then read a leading
  `q` as the child: the whole of the shorthand for qualified references, in
  typecheck and in the binary's nine callers of the walk. Now
  `src/imports.rs::install_declared_aliases` installs import aliases and
  export mounts only, and no writer keys a `mod` declaration.
- *The spec resolver.* It read a bare declared name in an import or export
  as `M.name`, and was built at eleven sites. Now
  `src/imports.rs::SpecResolver`, built by `SpecResolver::of(declarations,
  imports, exports)`, reads a written path from the top level, substituting
  a leading segment that names one of the module's own import aliases or
  mounts once.
- *`/mod`.* It called that resolver. Now `/mod`, `/exports` and `/doc`
  share `src/repl/commands.rs::module_argument`, which reads the name
  through the walk.
- *`/exports`.* `cranelisp_types::resolve_module_by_name_chain` tried
  `<current>.<name>` before the top-level name, by loaded table. Row MP-1a
  removed it; `/exports` reads through `module_argument`.

**Decision.**

- **The binary stops writing the child's entry, and the spec resolver
  returns the spelling.** Nothing else is needed for the rule.
  - A full path still resolves without the entry. For `M.q.r` written in
    `M`, the walk finds no alias for `M`, then none at `M.q`, and joins the
    segments, which is the answer the entry gave. Probed: `(a.q.r/h)` and
    `(import [a.q.r [h]])` inside `a` answer 11 today.
  - An import alias and a public mount keep their entries and their rules.
- **The alias walk does not change for row MP-1.** `ModuleAliasEntry`
  keeps its shape; row MP-1d, below, changes the walk's result. The rule is
  carried by what the binary no longer writes
  ([Principle 24](../design/arch/principles/24-resolve-once.md): one
  resolver, one reading of each path).
- **Typecheck does not change for row MP-1.** Row MP-1d, below, changes
  what its two calls of the walk receive. Its two reads of the walk and the
  self-qualified collapse in `resolve_type_expr_ctx` meet no child entry.
- **The frontend does not change for row MP-1.** `super` is expanded to
  the parent's path at capture, and that path now has one meaning. The
  capture residual of
  [int §6.9](../design/int/int.md#69-bare-module-names-in-import-and-export)
  closes. Rows MP-1b and MP-1c, below, publish that expansion and carry
  it in the spec.
- **`/mod`, `/exports` and `/doc <module>` take the typed name as a full
  path.** The step `design`(int) gave the three commands, resolve and then
  load, keeps its load and loses its resolve
  ([int §8.5.2](../design/int/int.md#852-the-module-argument-of-exports-and-doc)).
  `/doc q` missing a declared child `user.q` is then the rule, not a
  defect; `qa` restates cell C15.
- **The mount-alias refusal stays.** A mount named like a declared child
  would put two things at the full path `M.q`.
- **ACT-0995 and Q-0050 have no case.** A later `(mod q)` cannot change
  what an earlier import means.

**Public API, under the gate.**

- **Row MP-1: every baseline +0.** No item is added, changed or removed in
  any crate.
- **Row MP-1a stands, and no longer depends on a design choice: types −1.**
  `resolve_module_by_name_chain` reads a bare name as the current module's
  child first. Under the rule that is the wrong answer, and `/exports`, its
  one caller, reads the table at the typed path. No test names it.
  - *Bounded context: yes.* A removed item with no consumer
    ([Principle 02](../design/arch/principles/02-narrow-interfaces.md)).
  - *Simple API: yes.* The last second reading of a module name leaves the
    surface.
  - *Strongly typed: yes.* No definition changes.
  - *Build.* In the migration's types step. The binary's `/exports` site
    stops compiling until its step.
- **Rustdoc in types, no line.** `module_alias_key` and `ModuleAliases`
  describe a `(mod util)` short name. `arch` corrects both with the removal.

**Persistence and ABI.**

- `CACHE_SCHEMA_VERSION` +1: accepted programs change meaning. A cached
  module holds the bindings its imports made, so one compiled under the
  short name would restore a child where the source now names a top-level
  module. The step discards every such cache; no restore code reads an old
  binding. It rides a step the wave already takes (§4).
- **No new record fact.** A path has one meaning, and the module it names
  is a dependency the record already holds. The absence fact sized under
  the earlier reading is not needed.
- No `ABI_VERSION` step, no platform schema, no persisted shape.

**What it costs, by surface.**

| Surface | Work | Public lines |
|---|---|---|
| types (`arch`) | Row MP-1a's removal; two rustdoc corrections; row MP-1b's reading; row MP-1c's enum and the two spec fields; row MP-1d's walk and error variant | −1, +9, 3 changed |
| typecheck | Row MP-1d: the walk's two callers handle no module; the new variant is carried as a hard error | +0 |
| frontend | The specifier parser moved onto row MP-1b's reading and building row MP-1c's field | +0 |
| backend | The schema step only | +0 |
| the binary | Remove the two child-alias writers and the resolver's child reading at its eleven sites; `/mod`, `/exports` and `/doc` on the typed path; the session's removal of a displaced module's aliases loses its child names (`src/session_v4/lifecycle.rs`); ACT-0995's check is not built | none baselined |
| `stdlib/` | Four exports spelled in full: `core.syntax`, `core.io`, `core.trace` in `core.cl`, and `seq.lazy` in `seq.cl` | n/a |
| tests, user guide | The question's census: 12 test functions confirmed to use the short name, 23 candidates in 8 files, one guide passage. `qa` resolves the queue | n/a |

**The standard library is legal again.** `core` declaring `io` beside
top-level `io`, and `num` declaring `num`, collide with nothing: `io` is the
top-level module and `core.io` the child. No rename is needed, and Q-0056
is deleted.

**The import that does not finish (cell C6).**

- *Under the rule its program is an error.* With only the child's files on
  disk, `(import [q.r [h]])` inside `a` names a top-level `q.r` that does
  not exist. With no child entry the load drive finds no substitution and
  refuses at once, as the control without `(mod q)` does today. The cell's
  expectation becomes that refusal; the hang's trigger goes with the entry.
- *The mechanism does not go.* Probed on the checkpoint's debug build,
  `--run --no-cache`, in a scratch project: inside `a`, with
  `(import [(a.q p) []])`, the form `(import [p.r [h]])` gives no output in
  25 seconds and is killed. An import alias used as the leading segment of
  another import's path fails to finish the same way, and the rule keeps
  import aliases. The load drive substitutes the path through the alias map
  (`drive_through_mount` in `src/process_form/dependency.rs`); what then
  waits was not traced.
- *For `qa`:* a lead with a reproduction, not a graded defect. *For `spec`:*
  whether an import alias may lead another import's path; the question
  that ruled D left it outside. Either answer must finish.

**Does it fit S130: yes.**

- The compiler part is smaller than any earlier sizing: removals in the
  binary's step, which §5 already schedules, and one removed types line in
  the migration's types step.
- The work is the migration of what uses the short name: four library
  exports, the test functions `qa` confirms, and the guide's passage. The
  four exports and the tests land with the removal, or they go red.
- **A narrower slice** is not needed. The four exports can be respelled a
  wave early without harm: a full path means the same before and after.

**Declined.**

- *Keeping the child's entry and refusing its use.* A second mechanism to
  express that something is absent.
- *A warning for a path that would have meant a child.* It needs the
  declared children at every use site, which is the resolver this removes.
  `spec` decides whether the unknown-module refusal should suggest the full
  path; the binary can do that from the declarations at the refusal alone.

**For `qa`.** Condition 96 is restated: a short name is not a path. The
cells of the two earlier readings are withdrawn or re-pointed, C6 as above,
C15 as above, and R2 with Q-0050. Controls owed: a child reached by full
path and by a declared alias in each position; `super`; a cached module
compiled before the step does not restore.

**Row MP-1b: `super` in a module-name command.** `arch`, 2026-12-14, on
the return in
[int §6.9.2](../design/int/int.md#692-module-names-at-the-prompt). The
contract, its three answers and its assurance are in
[the row's section](../design/arch/interfaces.md#super-in-a-module-name-command-row-mp-1b).

- *The lead holds.* `crates/cranelisp-frontend/src/module_extract.rs::parse_module_spec`
  is the one reader of `super`: a specifier spelled exactly `super` becomes
  the containing module's path without its last segment, and a located error
  in a top-level module. It is private, and it takes a specifier form, not a
  string. No other non-test source in `src/` or the crates compares a module
  path with `"super"`.
- *Probed* on the checkpoint's debug build, `--no-cache`, in a scratch
  project where `a` declares the file-backed child `a.b`:
  - at the prompt in `a.b`, `/mod super` answers `Module 'super' not found`,
    `/exports super` the same, and `/doc super` answers
    `unknown symbol 'super'`;
  - `(super/f)` inside `a.b` is refused: `module 'super' referenced by
    'super/...' not found`; the full spelling `(a/f)` answers 7;
  - with `(import [(x a) []])` and `(import [super [f]])` inside `a.b`, and
    a top-level `x` that also defines `f`, the program answers the parent's
    7, not `x`'s 3.
- *Decision, as amended twice the same day.* The reading is one function in
  types, `ModuleReference::read`. It was first a frontend function. Row
  MP-1c moved its result type to types, and row MP-1d needs the reading
  inside the alias walk, which is in types and cannot call the frontend.
- *The commands add no step.* They read the typed name through the walk
  (int §6.9.2), and row MP-1d's walk answers the parent.

**Row MP-1c: a spec's module is a typed reference.** `arch`, 2026-12-14, on
`sprint`'s dispatch. The contract is in
[the row's section](../design/arch/interfaces.md#a-specs-module-is-a-typed-reference-row-mp-1c).

- *Read in source.* `ImportSpec` and `ExportSpec`
  (`crates/cranelisp-types/src/module.rs`) hold `module_path:
  ModuleFullPath`, serialised in a module's table. Outside tests, every
  reader of a spec's `module_path` is in the binary:
  - the spec resolver and the prelude test in `src/imports.rs`;
  - `src/cache/dependency_record.rs`, `src/process_form/dependency.rs` and
    `src/session_v4/test_runner/selection.rs`, each through the resolver;
  - `src/save.rs`, which renders it and filters the prelude by it.

  Specs are built in the frontend's parser, on restore
  (`src/process_form/cache_restore.rs`) and in the index worker; 71
  construction sites in 15 files, most of them tests.
- *Probed* on the checkpoint's debug build, in the third probe's project: at
  the prompt in `a.b`, one definition saves the module, and
  `(import [super [f]])` is written back as `(import [a [f]])` beside
  `(import [(x a) []])`. Under language §8.11.2.1 that saved line names
  `x`. It answers 7 today only because the alias row is not built.
- *Decision.* The spec holds `ModuleReference { Parent, Path }`, the type
  row MP-1b's reading answers. The field is replaced, so the
  compiler lists the readers
  ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md);
  the corollary of
  [Principle 24](../design/arch/principles/24-resolve-once.md), a resolution
  product travels typed).
- *Size.* Types +3 and 2 changed; the binary's readers above, with the resolver the one that names a module; one cache
  step, on row IV-1's (§4). No ABI step.
- *What int §6.9.7 changes.* The alias row applies to `Path` only, and a
  route's target that is `Parent` is not resolved through earlier routes.
  Regeneration writes `super` for `Parent`, so §6.9.8's *Not changed* line
  no longer lists the specs. The prelude test reads `Path` only.
- *Leads for `qa`, unclassified.* The regeneration above, which changes what
  the user wrote today. And a spec spelled `prelude` that an alias row would
  read through an alias of that name, which the prelude test by spelling
  does not see.
- *For `qa`.* The third probe in every mode and from a cache, with the
  control `(import [a [f]])` answering `x`'s 3 once the alias row is built;
  a saved `super` import and export still written `super`; a cache from
  before the step not restored.

**Row MP-1d: `super` in a qualified reference.** `arch`, 2026-12-14, on
`spec`'s report that the language already admits it (§8.6.6 step 3, §8.3.8,
§8.11.2.1). The contract is in
[the row's section](../design/arch/interfaces.md#super-in-a-qualified-reference-row-mp-1d).

- *Read in source.* No stage reads `super` in a qualifier. The frontend
  builds a qualified name without its containing module (`build_form` and
  `build_expr` take a form only). Every reader of a qualifier calls
  `cranelisp_types::substitute_module_alias` with the referring module:
  typecheck twice, `resolve_qualified` in types, and nine sites in the
  binary, the prompt's `resolve_symbol_arg` among them.
- *Decision.* The walk reads it, through row MP-1b's function. A frontend
  rewrite was declined: it needs the containing module in every builder
  entry, and it would not reach a qualifier that a macro produces or one
  typed as a command's argument.
- *The walk is fallible* (revised on `spec`'s reading, 2026-12-14,
  Appendix D: `super/f` and `/mod super` in a top-level module are errors
  even beside a top-level `super.cl`). Probed: with that file, `(super/f)`
  in the entry answers the file's 9 today. The first draft of this row
  returned the spelling unchanged, which reaches the file. The walk now
  answers `Option`, and `None` holds no path to look up.
- *A new error variant, not the unknown-module one.* Read in source:
  `ResolveError::QualifiedModuleUnknown` is the signal the binary promotes
  to a load of the named module (`crates/cranelisp-typecheck/src/checker.rs`,
  the resolution-gap arm). Reusing it would load `super.cl`.
- *A macro head is refused at expansion* (on `design`(int)'s return,
  int §6.9.8). Read in source: `resolve_macro_head` answers `Ok(None)` for
  the not-found class and `Err` for private, unknown-module and ambiguous
  heads. `NoParentModule` joins the errors. No line changes.
- *Size.* Types +4 and 1 changed. Twelve call sites handle `None`: one in
  types, two in typecheck, nine in the binary. Typecheck is no longer
  untouched by the MP-1 family.
- *For `qa`.* `super/f` from a child in a value, a type, a pattern and a
  trait position, in every mode; `/sig super/f`; the control under an alias
  named as the parent's leading segment; in a top-level module, `super/f`
  and each of the three commands refused both without and beside a
  top-level `super.cl`, the file not loaded; a macro head `(super/m …)`
  there refused with the parent error before any error in its arguments.

**Withdrawn with the earlier readings.** The designs written for them are
their owners' to withdraw: [typecheck §3.8](../design/typecheck/typecheck.md);
the contest and classification parts of int §6.9 and §7.6.7; band §4 and
§4.1.

### 3.11 Row MH-1: a macro template's references

`arch`, 2026-12-14 (Phase 3). Two rulings govern it: "Q57. B" as `spec`
transcribed it (language §9.8, §9.3.4, §9.3.6, §9.4.2; Appendix D Q-0057),
and "B" on the carrier (the sprint plan's rulings, *MH-1 carrier*). The
contract is in
[the row's section](../design/arch/interfaces.md#a-macro-templates-references-row-mh-1).
An earlier draft of this section, the same day, crossed the answer to
typecheck as a written path and listed five residuals; the carrier replaces
it.

**Read in source.**

- *The mechanism before Wave 3e.* The expander's qualify module (deleted in Wave 3e) rewrote one expansion's
  free template symbols into `module/name` spellings from its own lookup of
  the defining table, leaves a name the caller has, skips a symbol holding
  `/`, and leaves an unresolved name bare. Typecheck reads every spelling
  with the caller as referring.
- *`Sexp`* (`crates/cranelisp-types/src/sexp.rs`) is serialised, and its
  symbol is `Symbol(String, Span)`. Sites that name the variant: types 9,
  frontend 94, typecheck 8, backend 3, the binary 97, `tests/` 1; about 160
  of the 212 are outside tests.
- *The tree's references* are `Expr::Var { name, .. }`, and `SymbolRef`,
  `TypeRef` and `TraitRef`, each a written qualifier and a name. A call's
  head is an `Expr`. `Expr::Var` is built without a rest pattern at 35
  sites outside tests: backend 23, types 6, typecheck 5, frontend 1.
- *Typecheck already reads a name in a named module.*
  `TypeCheckEnv::with_scope(read, module, f)` builds the one
  `ResolutionScope` for any module, with that module's prelude bit from
  `PreludeFallback`.
- *Access from a named accessor is published:*
  `cranelisp_types::exposed_terminals(tables, module, name, accessor, span)`.
- *A macro's clause handles symbols as strings.* The binary marshals a
  form to the heap and reads the result back, and already tells an
  argument's own symbol from a new one in the result.

**Probed** on the checkpoint's debug build, `--run --no-cache`: `h` and `o`
each define `seven` (7 and 3), `m` imports `h`'s and defines
`(defmacro mk [] `(seven))`, and the entry imports `mk`.

- The entry answers 7.
- With `(import [(o h) []])` in the entry it answers 3: the caller's alias
  redirects the written `h/seven`.
- With `(defn seven [] 5)` in the entry it answers 7. This probe did not
  reach the caller-preference branch, which reads the caller's table as
  committed when the expansion runs.

**Decision.** A symbol carries where its reference is read, as a typed
value, from the expansion to typecheck.

- *Representation.* `ReferenceScope { Enclosing, Module(m) }`, a third
  field of `Sexp::Symbol` and a field of each reference node.
  ([Principle 20](../design/arch/principles/20-model-invariants-by-representation.md);
  the corollary of
  [Principle 24](../design/arch/principles/24-resolve-once.md): the product
  travels typed, and typecheck's is the one resolution.)
- *The binary no longer resolves a template name.* It stamps each
  expansion's own symbols with the defining module, and at the fixed point
  returns to `Enclosing` those a template binder or declaration of the
  same expansion binds. Macro heads are its one resolver call.
- *Typecheck reads a scoped reference at its module's top level* and
  judges access from the module being compiled. No new types function is
  needed for either.
- *No heap or ABI change.*

**Declined.**

- *A second symbol variant.* Every head test that matches `Sexp::Symbol`
  would miss a template's `if`.
- *A table from span to module beside the forms.* `TypeRef` and `TraitRef`
  hold no span, and a side table is a convention a builder can drop.
- *An optional path in place of the enum.* `None` would have to be read as
  a scope.

**Size.**

| Surface | Work | Public lines |
|---|---|---|
| types (`arch`) | The enum; the symbol's field; `Expr::Var`'s field; three reference types and their `new`; `MacroExpander`'s rustdoc; row MH-1b's removed field | +7, 4 changed, −1 |
| frontend | 94 symbol sites name a scope; builders copy it to `Expr::Var` and the three reference types at reference positions only; a type variable is always `Enclosing` | +0 |
| typecheck | The scoped read at each name read from a reference node; access from the current module; the module a gap names; call dispatch, the dependency order and the self-call test on the verdict; the ownership walkers on the verdict (row MH-1b) | +0 |
| backend | Its local-or-global decisions on the verdict (row MH-1b): the ownership plan, the free-variable analysis, variable and call compilation, utilisation; the cache step. Its node constructions are all in tests | +0 |
| the binary | Stamping at read-back; the fixed-point pass; qualifier scans and head recognition read a symbol's scope; the rewrite in `qualify.rs` goes; 97 symbol sites; the census | none baselined |

**Does it fit S130: yes, inside the one migration, behind a gate on the
last step.**

- It adds no broken-build window and no cache step of its own: the shapes
  change in the types step rows IV-1 and MP-1a to MP-1d already take.
- *The fit condition returned, from both crates.* `design`(typecheck)
  found five readers that re-read a name after resolution (typecheck
  §3.10): call dispatch, the carrier's `None` arm, the dependency order,
  the self-call test and the ownership walkers. `design`(backend) found
  seven sites that decide local or global by spelling
  ([binding scope](../design/backend/binding-scope.md)). This section's
  premise that the backend only builds nodes was wrong.
- *Why they are consistent today* (corrected on `qa`'s probe, evidence
  delta §3.25, reproduced: 2 where the template's own name answers 8). The
  rewrite leaves a template's name bare under a caller binder of its
  spelling, and typecheck binds it to the local. Every later reader by
  spelling agrees with that verdict, so the capture is wrong by the ruling
  but balanced. The carrier makes typecheck bind the definition while a
  reader by spelling still takes the local: the two disagree for the first
  time.
- *Weight of the ownership readers.* A template's `seven` under a caller's
  `(let [seven 3] …)` would take the local's ownership facts and counts.
  The failure is silent, it is a memory-safety failure, and the trigger is
  an ordinary program.
- *The control is the type, not the census.* Row MH-1b removes
  `MonoExpr::Var::name`. Searched in source: 13 patterns outside tests bind
  that name, 7 in typecheck's `ownership/` and 6 in the backend. Two are in
  files neither design names (`ownership/classify.rs`,
  `control_flow/sparkability.rs`). With the field gone each stops
  compiling. Typecheck's readers before monomorphisation keep the written
  name and are held by rows S3, S9 and S10.
- *Steps 1 to 4 change no current program.* A verdict agrees with the
  spelling wherever the rewrite has run, so the existing suite is the
  regression signal for the reader changes.
- *The gate.* The binary stamps only when both crates' rows are green with
  detection proofs and `qa`'s heap-balance cells pass on a stamping build.
  Otherwise S130 closes with the carrier unwritten and the rewrite kept,
  and seven cases stay open, nine red cells by name (evidence delta §7.6):
  a caller's alias, several candidates, a type position, a caller local, a
  definition at the prompt, an absent name that falls back to the caller,
  and a template's own alias or `super` path.
- *Neither correction changes the design or the gate.* The first sharpens
  row MH-1b's need: the readers are not wrong today, they become wrong at
  stamping. The second raises what a failed gate costs and lowers nothing
  the gate asks.

**On the earlier residuals.**

| Earlier residual | Under the carrier |
|---|---|
| The caller's alias redirects a template path | Closed. No path is written; the read-back refusal is not built |
| Several candidates in the defining module | Closed. Types filter them, as for any name |
| Type positions read from the caller | Closed. `TypeRef` and `TraitRef` carry the scope |
| A caller binder between a template's binder and its reference | Withdrawn. Ordinary lexical scope (`spec`, §9.8 and §4.3) |
| A declaration by an inner macro in a later sibling | Stays. A limit of the order the binary keeps forms in; `design`(int) may close it by holding a spliced group until it is fully expanded |

**On `design`(int)'s returns.** Deciding at the fixed point and walking
same-module macros both stand. The capture refusal is dropped. Row MH-1a is
withdrawn: the binary tests no syntax.

**A macro may not emit a module-phase declaration** (`spec`, 2026-12-14:
language §2.1 and §8.12.1). So no template specifier is read, and
`ModuleReference::Resolved`, added to row MP-1c for one, is withdrawn.
Probed: a macro emitting `(import [h [seven]])` is refused today, for the
wrong reason in each mode (`undefined variable: import` at the prompt; a
top-level expression in a file). `src/process_form.rs::begin_members` holds
the only deliberate refusal, for a written `begin`. The new refusal reads a
head's spelling and no scope, so it lands in the binary before stamping,
outside the step-5 gate, and stays whatever the gate decides (agreed with
`design`(int), expansion qualification §5.5).

**On the returns of `design`(frontend) and `design`(backend).** A type
variable is always `Enclosing`, an applied lowercase head included.
`Expr::var(name, span)` keeps two arguments and means `Enclosing`: its 429
uses are the compiler's own synthesis and tests, and the frontend does not
call it.

**Measured before it binds.** A template name absent from its defining
module becomes an error. The binary counts those first, over the suite,
`stdlib/`, `examples/` and `exemplar/`.

**Leads, unclassified.**

- *For `spec` and `qa`:* `/expand` and stored forms print a scoped symbol by
  its name alone, so `/expand` no longer shows `h/seven`. Whether REPL
  output must show the module is not decided here.
- *For `design`(int):* whether regeneration ever writes an `import` that a
  macro emitted.

**For `qa`.**

- A template's bare name, alias-led path and `super` path each answer the
  defining module's meaning from a caller that defines, imports, aliases or
  locally binds the same spelling. The second probe turns to 7.
- A template name with two candidates in its module is chosen by argument
  type.
- A template's type annotation, field type, trait bound and `impl` head
  name the defining module's type or trait.
- An argument and an introduced binding keep the caller's context; a
  caller binder between a template's binder and its reference binds it.
- A template name absent from the defining module is refused though the
  caller has it; a private one is refused outside the defining module's
  subtree and accepted inside.
- A template symbol passed through an inner macro keeps its module.
- Each of the above in `--run`, `--link` and the REPL, from a cache, and
  with the expansion inside a generic function that is monomorphised.
- A template name under a same-spelled caller local, as a call, as a value
  and captured by a closure, with the heap balanced: the gate on stamping.
- A macro that emits `import`, `export`, `mod` or `platform` is refused as
  such, alone and inside an emitted `begin`; grade today's wrong-reason
  refusals.
- The later-sibling declaration, as the one known refusal.

### 3.12 Row SH-2: a deferred rollback lives with its trait home

**Approved by `arch`, 2026-12-15 (Phase 5).** Not escalated: each answer is
yes, and no module's intent changes. It answers the staging-owner
contract's falsifier, which fired
([S117 conformance recovery §2.4.1](../design/int/s117-conformance-recovery.md#241-the-staging-owner-row-sh-1s-binary-interior-designed-2026-12-05-built-s127-as-srcworkerimpl_shellsrs),
*Falsifiers*: "If it is observed, the drain moves under the home guard
through `arch`").

- **Need.** `qa` reproduced the refusal deterministically
  ([S130 evidence delta §11](../tests/plan/s130-evidence-delta.md), *An
  intermittent staging-token refusal*): a REPL `begin` prepares its
  definitions as a cluster (`src/eval.rs`, Wave 3c's stop), drops it, and
  the dropped owner queues its shell rollback on the session because another
  thread holds the home's `DashMap` shard
  (before SH-2; the drop is now `src/worker/impl_shells.rs::roll_back_or_park`). The next `prepare_unit`
  restages the same key, under typecheck's blocking `get_mut` on the home
  (`cranelisp-typecheck` `checker.rs::symbol_table_mut_in`), and
  `SymbolTable::stage_trait_impl_shell` refuses: the key is still in the
  registry's `staged_shells`. A valid program is refused; a sprint
  regression, fixed in S130.
- **Opened, 2026-12-15.** `crates/cranelisp-types/src/module.rs`
  (`TransactionRegistry`, `StagedImplShell` and its `Drop`,
  `stage_trait_impl_shell`, `rollback_trait_impl_shell`,
  `enrol_written_trait_impl`); `src/worker/impl_shells.rs`; `src/eval.rs`
  (the `begin` stop); `crates/cranelisp-typecheck/src/traits/impl_check.rs`
  (`stage_trait_impl`) and `checker.rs`. Every claim above holds as stated.
- **Decision: the contract's remedy, placed in types, not typecheck.** The
  guard that already holds the home when a key is restaged is the `&mut`
  receiver of `stage_trait_impl_shell`. A token whose home is held is
  parked in that home's own transaction registry, which the token already
  points to without the table guard. Every writer of a shell key in the
  types crate applies that key's parked rollback first, under the guard it
  holds. A restage therefore cannot meet a pending rollback anywhere, for
  any caller: the refusal becomes unconstructable
  ([Principle 18](../design/arch/principles/18-enforce-invariants-structurally.md)).
  The registry already records "this key has a live token"; the session
  queue held a second copy of that fact
  ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
  The contract assumed the guard sat in typecheck and so cost an
  inter-crate change there; typecheck changes nothing.
- **Declined: a drain at each restaging site** (option b). It holds only
  where a caller remembers it; the `begin` stop is the second restaging
  pattern after a gap retry, and the next would need its own. It also does
  not close this caller: the drain must not wait, so a holder still present
  at the drain leaves the token queued, and the restage blocks on the home,
  acquires it once freed, and collides. That race is the residual hazard the
  contract named; `qa`'s control passed because its plant fails only the
  first attempt.
- **Delta, in `crates/cranelisp-types/src/module.rs`.**
  - `pub fn defer(self)` on `StagedImplShell<C>`. Parks the rollback with
    the token's trait home without taking the home table. The key stays
    reserved until the parked rollback is applied. Callable on any thread
    holding no guard on the home; it takes only the registry's lock.
  - `pub fn roll_back_deferred_impl_shells(&mut self) -> Vec<CranelispError>`
    on `SymbolTable<C, L>`. Applies every rollback parked with this table
    and returns each refusal, so the caller reports it.
  - Change of meaning, no line: every writer that can reach a shell key
    applies the key's parked rollback, if any, before writing it, so the
    write acts on the restored entry. The writers are
    `stage_trait_impl_shell`, `enrol_written_trait_impl`, publication
    (`publish_staged` and `publish_compiled_staged`, for each key the
    staging table writes), `install_binding` and `remove_non_callable`. A
    refusal of that rollback is the write's error; the four writers that
    report `LifecycleError` report it as `WrongState` at the key. A
    rollback applied before a write that is then refused stays applied: it
    completes an earlier discard.
  - Excluding the two generic writers from shell keys was declined:
    module unload removes a shell an unloaded module wrote through
    `remove_non_callable` (`src/session_v4/lifecycle.rs`), and a type-level
    exclusion would need a second symbol map.
  - **Writer census** (2026-12-15, `review` session 185012e9's request).
    Every other writer of the symbol map refuses a key an impl shell
    occupies by its own precondition: the callable funnels need a vacant
    key or a callable (`declare`, `install_callable_family`,
    `install_settled_callable`, `install_trait_method`, the settle,
    retire, release and setter funnels, the synthesised-member
    replacement), and `retain_callables` refuses a present non-callable.
    `rollback_callables` restores only names retained as callable or
    absent; that no caller retains a shell key is asserted, falsified by a
    shell-key name in a retained batch.
  - `defer` hands the key's reservation to the parked rollback before it
    releases the registry lock, so the consumed token's drop never touches
    the reservation. A successor staged in between keeps its own.
  - Interior obligations, for the implementer: a parked rollback holds no
    `Arc` to its own registry (a cycle would leak the table's transactions);
    `TransactionRegistry` may become generic over the code store to hold the
    prior entry. Order across parked rollbacks is immaterial, because the
    registry admits one live token per key. `commit`, `trait_home`,
    `rollback_trait_impl_shell` and the token's `Drop` do not change.
- **Consumers.** The binary only. `ImplShells`' drop defers a token whose
  home is `Locked` with `defer`, and the session holds no token. The drain
  sites stay, to shorten the window in which a reader sees a rolled-back
  shell, and call `roll_back_deferred_impl_shells` on each free home that
  may hold one. Which homes the binary visits, and whether
  `drain_at_teardown`'s assertion retires, are binary `design`'s. Typecheck,
  backend and the index worker: none.
- **Three answers, for `cranelisp-types`.**
  - *Bounded context: yes.* Types owns the table's transactions and the
    token; a pending rollback is that transaction's state. The binary keeps
    only the policy of when to try.
  - *Simple API: yes.* One verb for "the home is busy; undo me under its
    next guard", one to apply what is parked. No caller has to remember a
    drain before it stages.
  - *Strongly typed: yes.* A parked rollback is consumed by value, cannot
    reach another table's registry, and a restage over it is not
    expressible. No register grade drops; the restage refusal rises from
    asserted to structural.
- **Persistence, ABI and baseline.** None: the registry is not serialised.
  Types +2; every other baseline +0.
- **Grade after the change.** Structural for the restage refusal. The
  reader window (a rolled-back shell still visible until the next write or
  drain on its home) is unchanged: asserted, with the contract's falsifier
  of a cluster that binds to a shell whose methods never published.
- **Evidence.**
  - Types module rows: stage, `defer`, stage the same key again succeeds and
    reads the prior entry (red against a planted stage that skips the parked
    rollback); `enrol_written_trait_impl` over a parked key likewise; both
    publication entry points over a parked key, and a publication refused
    when that rollback is; a deferred token dropped after a successor is
    staged leaves the successor reserved (red against the drop that
    released by lookup, `review` session e603f429); `install_binding` and
    `remove_non_callable` over a parked key act on the restored shell, and
    are refused when its rollback is (`review` session 185012e9);
    `roll_back_deferred_impl_shells` restores the prior exactly and returns
    a refusal when the key was changed; a table dropped holding a parked
    rollback releases its registry.
  - The binary module row `qa` specified: hold the home's shard on another
    thread around the first prepare, release it, then run the `begin`. Red
    before, green after. The e2e cell stays as it is.
- **Build order.** `dev`(types) first, with its rows; then binary
  `design` states the owner's and drain sites' interior and amends the
  staging-owner contract; then `dev`(binary) with `qa`'s row.

## 4. Persistence and ABI

- **`ABI_VERSION`:** no step, unless the user chooses §2.2's larger table.
- **`CACHE_SCHEMA_VERSION`** is the backend's constant, now 44. Each of
  these steps it in its own change-set:

  | Change | Why |
  |---|---|
  | DG-1 | Emitted glue behaves differently |
  | IV-1 | Persisted shapes change |
  | ACT-1117 and ACT-1112 | The accepted programs change. One step if they land in one wave |
  | ACT-1139 | A stored record's validity rule changes |
  | MP-1 | The accepted programs change meaning. One step with ACT-1139's if they land in one wave |
  | MP-1c | A persisted shape changes. It is the step row IV-1 takes, since both ride one migration |
  | MH-1 | `Sexp` and the tree are persisted shapes, and accepted programs change meaning: a template's names bind where the macro is defined. It is the step row IV-1 takes |
  | MP-1d | The accepted programs change: `super/f` in a child is accepted, and in a top-level module beside `super.cl` it is refused. It is row MP-1's step |
  | ACT-1120, ACT-1119, ACT-0972, if accepted and built | Slot assignments, accepted programs, a persisted shape |

- **Row MC-1 owes no step:** nothing persisted and no accepted program or
  emitted code changes.
- **Row RT-1 (§3.9) owes no step of its own:** no shape changes, and the
  accepted-program change is typecheck's comparison, inside IV-1's step.
- **Row TS-1 (§2.2) owes one step:** a persisted shape changes. It is the
  step row IV-1 takes, since both ride one migration.
- **A step owed by a change in another crate** is a one-line edit to
  `crates/cranelisp-backend/src/cache/mod.rs`. The dispatch for that wave
  names it, so the edit is not an unowned reach into the backend.
- **No platform schema is regenerated** by any row.

## 5. The order the boundaries impose

1. **Rulings and intake.** ACT-0985 and ACT-1128 are ruled before Phase 3's
   typecheck and `src/` design. `qa` found ACT-1123 and ACT-1022 not to be
   defects, so no design follows.
2. **Phase 3.**
   - `arch`, done: IV-1's exact lines, DG-1's entry, CE-1's amendment, row
     MC-1, and the measurements of EL-1 and R18-1.
   - `design`(intrinsics): the drain entry's record and its tests (§3.5).
   - `design`, one surface at a time: backend (DG-1), typecheck (IV-1, the
     overloaded-call result, ACT-0985's answer), frontend (IV-1's head and
     bound), `src/`, platform.
3. **Phase 5.**
   1. **Intrinsics, then backend.** DG-1: the entry, then the glue that
      calls it.
   2. **Types, then frontend, typecheck, backend's one read, the binary.**
      EL-1 and IV-1 as one
      [approved cross-crate migration](METHOD.md#23-gates-that-are-cranelisps-own):
      the workspace does not build between the types step and the binary's.
      Typecheck's two overloaded-call cells and ACT-1135 close in its step.
      Row MC-1's types and typecheck lines ride this migration, so each
      crate is visited once. Row R18-1 rides it too (user ruling,
      2026-12-13).
      - *Types*, by `arch`: every line of EL-1, IV-1 and MC-1, R18-1's
        removal, TS-1's attribute and RT-1's publication rule, in one
        change-set with the module tests the IV-1, TS-1 and RT-1 records
        name. Row MP-1a's removal and rows MP-1b, MP-1c and MP-1d join it (§3.10),
        and row MH-1's carrier (§3.11). Nothing lands ahead of it: an added type with no consumer is
        not landed.
      - *Frontend:* EL-1's field uses; IV-1's head, bound conversion and
        bound type variable; the specifier parser moved onto row MP-1b's
        reading and building row MP-1c's field; row MH-1's scope named at
        each symbol site and carried to reference nodes.
      - *Typecheck:* EL-1's uses; IV-1; MC-1's line; R18-1's stamping; row
        MP-1d's two call sites; row MH-1's scoped read.
      - *Backend:* EL-1's uses, two test files that build `ConstrainedMeta`,
        and one `CACHE_SCHEMA_VERSION` step for IV-1, R18-1 and TS-1 together.
      - *The binary:* last. The ten cells and the suite are the signal that
        the migration is done; a workspace that builds is not.
   3. **`src/`.** L-1, L-7, ACT-1127, ACT-1132, the capacity
      diagnostic's conversion and location (row MC-1), ACT-1139. Row MP-1's
      removals, with the library's four exports and the tests that use a
      short name in the same change-set; ACT-0995 is not built (§3.10). CE-1 is not
      built in S130 (user ruling, 2026-12-13); when it is, it is a backend
      step and then the binary's.
   4. **Platform.** LH-1; every in-repo platform is rebuilt.
   5. **The library moves.** ACT-1112 after `qa`'s measurement: backend, the
      binary, then `stdlib/`, examples and tests that name `primitives/race`.
      ACT-1117: the binary, `stdlib/`, then the three examples.
   6. **`stdlib/`.** FIXME 0800 on the user's choice; `Ord String` if
      ACT-1120 is accepted, after its primitives step.
4. **Checkpoint.** Baselines are regenerated once and compared with §3.

**The plan's shape lists no types or frontend step.** Step 2 above needs
both. Backend goes first because the migration in step 2 leaves the
workspace unbuildable until its last crate.

## 6. Scope adjustments recommended

1. **ACT-0972: rule if wanted, build outside S130.** Its own record says it
   is not a defect. The build is a five-crate migration on the types and
   frontend surfaces IV-1 already occupies, and it does not move the exit
   bar.
2. **FIXME 0915: build CE-1 and the projection only if `qa` finds a public
   trigger.** The record says no legitimate public trigger exists; the one
   witness is private. Without a trigger the user accepts it by name as a D
   residual with its falsifier, a public codegen error whose subject is
   `__expr` or an instance key. CE-1 stays approved for the sprint that
   builds it.
   **Ruled 2026-12-13, verbatim: "Q7 B".** `qa` found no trigger; nothing is
   built in S130 and the fault is carried on that falsifier.
3. **FIXME 0929: `arch` recommends building row R18-1 in S130.** It is an
   assurance debt with a passing census, not a graded defect. The
   measurement shows no change to `MonoDefnVariant` and a one-line types
   delta in crates the IV-1 migration already visits (§3.5).
   **Ruled 2026-12-13, verbatim: "Q8 A".** Row R18-1 is built in S130.
4. **ACT-1009: a ruling without a build is a complete outcome for S130.** It
   is a capability on the surface the `src/` defect wave occupies.
5. **Not challenged:** every other item.

## 7. For the user

### D1. Row IV-1, the impl-fixed trait variable

- **Problem.** The rule is specified and ten cells fail on it. Building it
  changes four types records, one of which every context reads.
- **Resolution recommended.** The shape of §3.1: a closed head, a written
  bound with its argument, a resolved bound with its binding, and one
  published binding for each impl. `arch` and `design`(typecheck) fix the
  exact lines in Phase 3, and they are presented at the Phase 3 → 4
  checkpoint.
- **Trade-offs.** It is the sprint's largest change and holds the types,
  frontend, typecheck and binary surfaces in one migration. One rule stays
  stated and not represented. The alternative is to carry ACT-1134 again,
  which leaves ten reds and contradicts the sprint's goal.

### D2. ACT-1128, the cap

Decided on 2026-12-13: no "no cap" in S130, and then the ruling of S130-Q1,
a floor of 1,024 callable symbols a module with each implementation's limits
stated against it. `arch`'s assessment is §2.2. Three things are now the
user's:

1. **The limit this implementation declares.** It is 1,024 slots, which is
   1,024 callable symbols only when each takes one slot. Measured, a module
   of ordinary code is full between about 450 and 1,024 symbols. Either the
   statement of limits says so and conformance to the floor is recorded as
   partial, or the table grows. `arch` recommends the first for S130 and a
   larger table with the next ABI step taken for another reason. No table
   size is the floor read strictly; that is the growing table D2 already
   put outside S130.
2. **Change TS-1: a restart returns the slots a session retired.** Today a
   REPL session's type-changing redefinitions use up the entry module for
   good, across restarts, until its file is edited outside the REPL. The
   change is one attribute and a cache step, measured in §2.2. It reverses
   the S100 deferral of backlog item 0466, whose recorded cost was wrong.
   `arch` recommends building it in S130. **Decided: "build now",
   2026-12-13.**
3. **The residual either way.** Inside one REPL session, each redefinition
   that changes a callable's type, or a macro's clause count, uses a slot
   until the module's file is saved or, with TS-1, the session restarts.
   Reusing those slots inside a session does not fit S130.

### D3. Row EL-1, fixing the large error at its owner

- **Problem.** The ruling was to fix typecheck's large results. The large
  type is `cranelisp-types`'.
- **Resolution.** Approved by `arch` as §3.2, on three yes answers. It is
  reported here because it is a types change the ruling did not name.
- **Trade-offs.** About 26 field uses move to methods across four crates. The
  alternative, a crate-wide allowance in typecheck as backend and frontend
  have, costs nothing and fixes nothing.

### D4. The three scope adjustments of §6

ACT-0972's build, FIXME 0915's projection, and FIXME 0929 after its
measurement. The user's rulings of 2026-12-13 settle the last two: "Q7 B"
carries FIXME 0915 unbuilt, and "Q8 A" builds row R18-1 (§6).

### D5. ACT-1142

Confirm it does not ride S130 unless §3.7's condition fires.

### Also reported

Rows LH-1 and CE-1, approved by `arch` on three yes answers, and the changes
of §3.6.

**Added in Phase 3, for the Phase 3 → 4 checkpoint.**

- **Row IV-1's exact lines are fixed (§3.1).** Types: 19 added, 4 removed, 7
  changed; every other baseline +0; one cache step. For the user:
  1. *One rule no type carries.* A binding is present exactly for an
     impl-fixed trait, on a bound and on an impl's record (seen at D1).
     `arch` recommends it. The receiver is not a second: `arch` decided it
     on three yes answers and withdrew the question put to the user
     ([the receiver is recorded](../design/arch/interfaces.md#the-receiver-is-recorded-not-derived-at-each-call)).
  2. *What differs from the D1 shape* is the table in §3.1: a bound's
     arguments are kept as written, the binding is on the writer's record
     only, and five lines of scope were added by `design`(typecheck)'s
     questions.
  3. *A bound type variable in a type expression is new grammar.* REPL §1.4
     already requires a displayed `Fn` type to be accepted as an annotation;
     language §2.4 has no production for `:Trait a` inside a type. `spec`
     transcribes it on the user's word, with its subject limited to a type
     variable.
  4. *The pasteable cell needs more than the row.* An annotated polymorphic
     name is refused as ambiguous today, for `:(Fn [a] a) id` as well. Either
     that takes the display disposition of spec §3.11.2 in S130, or the cell's
     pasteable leg stays red and is carried by name.
  5. *ACT-1142* (D5): the row adds one method to `SymbolTable` and changes no
     signature. `arch` reads the trigger as not met.

- Row DG-1 is approved on three yes answers (§3.5): one intrinsics catalog
  entry, every baseline +0, no `ABI_VERSION` step, `CACHE_SCHEMA_VERSION`
  +1. An `IO` chain's release at depth is not built by it; `qa`'s cell
  decides whether intrinsics builds that in S130.
- Row CE-1 is amended since the user saw it (§3.4): the backend's error also
  loses its `Display`, and `CodegenFailed` carries its typed target. It is
  not built in S130 (user ruling, 2026-12-13).
- Row MC-1 is new and approved on three yes answers (§3.8). The capacity
  diagnostic needs five public lines in types and typecheck, which Phase 2
  recorded as none. It holds under the user's ruling of S130-Q1: the floor
  is in callable symbols, the refusal is still a failed slot mint (§2.2).
- ACT-1139's design is confirmed at +0 public API with one cache step
  (§3.6). `qa` regraded it A; it is fixed in S130.
- Row RT-1 is new and approved on three yes answers (§3.9): publication
  admits a re-established trait, so its documentation and default templates
  update. Every baseline +0, no cache or ABI step of its own. It is the fix
  path for cells W4 and W5, whatever grade Q-0020 gives W5.
- Row MP-1 is re-sized on the user's ruling "D" (§3.10): the binary stops
  installing a child's short name, with no public line. Row MP-1a removes
  one types function. It fits S130. For the user:
  1. *The standard library needs no rename.* Four of its exports are
     respelled as full paths.
  2. *An import that never finishes survives the ruling in one form:* an
     import alias used as the leading segment of another import's path
     (§3.10, probed). `qa` grades it; `spec` says whether the path is legal.
- Rows MP-1b and MP-1d are new and approved on three yes answers (§3.10):
  the spelling `super` has one reader, in types, and the alias walk calls
  it. A qualified reference `super/f` then reaches the parent, which the
  language already requires and the compiler refuses today, and `/mod`,
  `/exports` and `/doc <module>` take `super` with no step of their own.
  Types +6 and 1 changed, frontend +0, on row MP-1's cache step. For the
  user: the parent rule moves from the frontend's parser to types, beside
  the alias walk; `arch` judges neither crate's intent changed. The walk
  answers `Option`, so `super` in a top-level module names nothing even
  beside a file `super.cl`, as `spec` reads the language.
- Rows MH-1 and MH-1b are approved on the rulings "Q57. B" and "B" for
  the carrier (§3.11). For the user, the exact lines: a new
  `ReferenceScope`; a third field on `Sexp::Symbol`; a field on `Expr::Var`,
  `SymbolRef`, `TypeRef` and `TraitRef`; `MonoExpr::Var::name` removed.
  Types +7, 4 changed and −1, every other crate +0, no ABI step, the cache
  step row IV-1 takes.
  1. *It rides the one migration and changes behaviour only at the
     binary's step, which is gated.* Typecheck's ownership inference and
     the backend's ownership plan read variables by spelling today; a
     template name under a same-spelled caller local would take the
     local's counts. Removing the name makes every such reader a compile
     error. If the gate is not met, S130 closes with the carrier unwritten
     and today's rewrite kept, and seven cases return to the user as open
     (§3.11).
  2. *One refusal stays:* a template that refers to a name an inner macro
     declares in a later sibling form.
  3. *Macros that lean on the caller's scope stop compiling.* A census
     runs before stamping is built.
  4. *`/expand` prints a template's name without its module* unless `spec`
     says otherwise.
- Row MP-1c is new and approved on three yes answers (§3.10): an import or
  export spec holds a typed reference in place of its path, so a `super`
  import is never read through an alias and a save writes `super` back.
  Types +3 and 2 changed; the cache step is row IV-1's. For the user: a
  save rewrites `(import [super …])` as the parent's full path today
  (probed); `qa` grades it.
- Row EL-1's measurement is done (§3.2): `CranelispError` goes from 224 to
  112 bytes, under the lint's 128, and all 164 findings on typecheck clear.
  The margin is 16 bytes and `Platform` sets it. ACT-1135 closes with the
  row, with nothing left to accept.
- Row R18-1 is measured and approved (§3.5), and the user ruled to build it
  in S130 (2026-12-13). No caller passes a residual type, no view is built
  for a generic template, and the backend reads no placeholder. The build is
  types −1 in crates the migration already visits.

## 8. Records verified

| Record | Opened | Finding |
|---|---|---|
| ACT-0985 | spec §3.9.2, §3.9.3; `traits/registry.rs`; `program/register.rs`; appendix D S127-Q2 | Stands. Decision 4 is unruled |
| ACT-1128 | `crates/cranelisp-types/src/pipeline.rs`, `got.rs`, `module.rs`; load-drive design §4.4. Phase 3: every mint and retirement site in `module.rs`; the entry preload in `src/session_v4/lifecycle.rs`; `src/cache/dependency_record.rs`; probes in each mode | Stands. The cap counts slots, not definitions, and not callable symbols (§2.2) |
| Backlog item 0466 (Phase 3) | `module.rs` (`retired_slots`, the allocator); the entry preload; a restart probe | **Stale, corrected.** It names a stored high-water mark that no longer exists and costs a kept retirement in bytes; the cost is capacity (§2.2) |
| [Session transaction](../design/int/session-transaction.md) §7.5 and §8.2 (Phase 3) | `release_bodies_the_recompile_restages`; a restart probe | **Partly stale; `design`(int)'s.** §7.5 still calls the preload's `k + 1` retirements a launch a confirmed defect, which §8.2 records as closed, and §8.2 says the fix is uncommitted. It is in `cacc2f7a` |
| ACT-1119 | `ast.rs` (`Visibility`), `check.rs` (`TypeDefInfo`); spec §5 binder table | Stands |
| ACT-1120 | `crates/cranelisp-primitives/src/declarations.rs`, `string.rs`; its baseline | Stands |
| ACT-1009 | The action's own S125 disposition; not re-opened in source | Not re-verified beyond the record |
| ACT-0972 | `sexp.rs`, `reader.rs`, `defmacro.rs`, `ast_builder.rs` | Stands |
| ACT-0995 | `src/process_form/form_dispatch.rs` | Stands |
| ACT-1117 | `src/bootstrap.rs`; `stdlib/fn/result.cl`; the test runner; test discovery | Stands. The bootstrap comment's citation is stale |
| ACT-1112 | `compiler/apply.rs`, `control_flow/select.rs`; core and library boundary rows CL31, CL32 | Stands. The equivalence is structural in source |
| ACT-1134 | `ast.rs`, `check.rs`, `types.rs`, `lifecycle.rs`, `module.rs`; spec §7.1, §7.3.6, §7.4.1, §7.8, §3.4, §3.5, §3.9.2; `tests/s127_impl_fixed.rs` | Stands. The carried row's seams are current |
| ACT-1127, ACT-1132 | `src/scheduler.rs` (function names only) | The named paths exist. Mechanisms not re-derived |
| ACT-1123, ACT-1022, FIXME 0889, FIXME 0800 | The records only. Phase 3: S130 evidence delta §4 | `qa` found the first three not to be defects; ACT-1123 was built in S127. FIXME 0800 is a library choice |
| ACT-1139 | `src/cache/dependency_record.rs`; int §7.6 known gap 5. Phase 3: int §7.6.6; `src/platform.rs` (`PlatformFnSpec`); the record's type | Stands. The design's source readings hold |
| The capacity cells (Phase 3) | S127 evidence delta §19.19; `module.rs` (`GotExhausted`, both mints and their callers); `lifecycle.rs`; typecheck `result.rs`, `form.rs` and the minting call sites; `src/worker.rs`; `error.rs`; both baselines | **§1.3's Phase 2 finding was wrong:** it was made without opening typecheck's mapping. Corrected as row MC-1 |
| Q-0051, ruled D on 2026-12-14 (Phase 3) | `src/imports.rs` (`DeclaredChildren::resolve`, its eleven construction sites, `install_declared_aliases`); `src/process_form/dependency.rs` (`register_submodule_alias`, `drive_through_mount`); `src/repl/commands.rs` (`resolve_mod_target`); `src/session_v4/lifecycle.rs` (the alias removal, `resolve_module_by_name`); `crates/cranelisp-types/src/resolve.rs` (`substitute_module_alias`, read for a full path with no child entry) and `module.rs` (`resolve_module_by_name_chain`); `stdlib/core.cl`, `stdlib/seq.cl`. Four probes on the checkpoint's debug build in a scratch project | Language §8.11.2.1 still holds an earlier reading; `spec` is re-transcribing. The designs written for the earlier readings (typecheck §3.8; int §6.9, §7.6.7, §8.5.2; band §4) are their owners' to revise. The census of short-name uses is the question's, not re-run here |
| ACT-1135 | `crates/cranelisp-types/src/error.rs`; typecheck's `result.rs` and baseline; the allowances in backend and frontend. Phase 3: clippy on the crate | Stands. The crate reports 164 findings in all; the record's 23 is the S127 increase |
| ACT-1142 | The S129 review §6 | Stands |
| FIXME 0915 | `crates/cranelisp-backend/src/error.rs`, `lib.rs`; the binary's six call sites; `lifecycle.rs` (`CallableTarget`, `template_owner`) | **Partly stale.** "Needs a public change in types" does not hold: the change is the backend's alone (§3.4). The S125 note is `design`(backend)'s to correct |
| FIXME 0929 | `mono_expr.rs`, `test_support.rs`; concrete boundary §3.1.1; the callers. Phase 3: the four call sites, run under a probe | Stands. The builder's rustdoc overstates its population (§3.5) |
| L-1, L-3, L-7 | S129 evidence delta §16.1, §16.3, §20, §21; `crates/cranelisp-platform/src/declare.rs` | Stand |
| The long-list cells | `tests/spec_12_runtime.rs`; drop glue §1, §3.2, §3.5; `drop.rs` (`release_walk`, `consume_io_tree`, `consume_closure`, `free_io_node`); `catalog.rs` and `catalog/signature.rs`; the platform crate's bump rules | Stand. The backend locus is provisional in the cell |

## 9. Phase 3 work this review creates

- `spec`: the batch of rulings, with §2's costs beside each question.
- `arch`: §5.5.4's
  text with LH-1's source change; bounded contexts §4b and register R15 with
  DG-1's source change. DG-1's, CE-1's and the capacity returns are answered
  (§3.4, §3.5, §3.8).
- `arch`, with ACT-1139's source change:
  [platform interface](../design/arch/platform-interface.md) §2.1 loses its
  ACT-1139 point, and §6.5 states that a platform is a member of each
  importer's dependency record, keyed by the interface the session staged.
  §6.5's sentence about the persisted module metadata stays; it is still
  true.
- `design`(int): band §5's location, by typed reads from row MC-1's key,
  and its fallback.
- From the capacity assessment (§2.2): `spec` states the limit in slots with
  the counting rule and marks conformance as the user decides (D2); `qa`
  decides whether a generated key's refusal and change TS-1 are owed cells;
  `design`(int) corrects session transaction §7.5 and §8.2, and with TS-1
  §8.1 and §8.4.
- `design`, one surface at a time: backend, intrinsics (DG-1's entry),
  typecheck, frontend, `src/`, platform.
- From IV-1's exact lines (§3.1):
  - `design`(typecheck): traits §3.3.3's lines (`WrittenTraitImpl::new`
    unchanged, its binding set at the settlement point, `ImplBinding::new`
    returning `Option`), §3.3.8 as answered, both receiver producers in
    `traits/registry.rs` through the checked `TraitMethodRecord::new`, an impl
    target's bound read as a `BoundRef`, the positions that admit a bound
    type variable, and `check_type_expr`'s refusal.
  - `design`(frontend): the seven points of
    [the frontend's part](../design/arch/interfaces.md#the-impl-fixed-trait-variable-row-iv-1).
  - `design`(int): display and `.cl` regeneration of the three heads, an
    applied bound and a bound type variable; the redefinition comparison with
    the binding (the binder has no binary site, §3.1); `type_expr_mentions` over a bound's
    arguments; `written_type`, which now returns `None` for a type that holds
    a bound.
  - `spec`, on the user's word: the type-expression production for a bound
    type variable (language §2.4); whether an impl target's bound may take an
    argument (§7.3.6); `design`(typecheck)'s display question for a binding
    variable that occurs nowhere else. Also REPL §1.4's example
    `:(Fn [:num.num/Num a :a] a)`, whose `:a` introduces nothing.
  - `qa`: attribution of the ambiguity refusal on an annotated polymorphic
    name, with the probe of §3.1; cells for a bound type variable accepted in
    an annotation and refused on a non-variable, in a `deftype` field and in
    a platform signature; the display lead of §3.1.
- From row RT-1 (§3.9):
  - `design`(typecheck): traits §2, *Not designed*, becomes the staged
    write: a probe hit in live stages the declaration, a hit in staging
    writes nothing. Its module cells for an accepted declaration observe the
    staged records, not an empty staging table.
  - `design`(int): that the guard and `commit_staging_to_live` admit a
    staged trait and its method keys over live ones, that the backing form
    becomes the new declaration, and what a restart then materialises.
  - `qa`: cells W4 and W5 have a fix path in S130; whether the restart and
    the two-declarations-in-one-unit cases are owed cells.
- `qa`: the evidence delta and grades; ACT-1112's measurement; attribution
  of ACT-1123, ACT-1022 and FIXME 0889; whether FIXME 0915 has a public
  trigger. Delivered in the S130 evidence delta.
- From row MP-1 as re-sized for "D" (§3.10):
  - `arch`: row MP-1a's removal and the two rustdoc corrections in the
    types step; with the source change, scoped module aliases §2.1, §2.2
    and §3 lose the submodule short name and its two writers, and
    interfaces *Resolution* and BC 7 follow.
  - `design`(int): revise int §6.9, §7.6.7, §8.5.2 and band §4, §4.1: the
    two writers and the resolver's child reading removed; the three REPL
    commands on the typed path; ACT-0995 withdrawn; the hang's mechanism
    traced from the import-alias reproduction.
  - `design`(typecheck): withdraw typecheck §3.8's collision design.
  - `design`(frontend): `parse_module_spec` on `ModuleReference::read`, the
    specs built with `module`, and the parser's rows. The frontend
    publishes no item for rows MP-1b to MP-1d.
  - `design`(int): §6.9.2 and §8.5.2 need no `super` step (row MP-1d);
    §6.9.7, §6.9.8 and regeneration take row MP-1c (§3.10); the macro
    template lead of row MP-1d.
  - `design`(typecheck): row MP-1d's two call sites and the new variant.
- From row MH-1 (§3.11):
  - `arch`: the types lines in the migration's types step, with a
    round-trip row for a scoped symbol and each reference type.
  - `design`(frontend): which builder positions are references and copy
    the scope; that binders, declaration names, syntax heads, type
    variables and quoted data ignore it. Row MH-1a is withdrawn.
  - `design`(typecheck): the scoped read at every name read from a
    reference node, skipping the local environment; access from the
    current module by `exposed_terminals`; the module a resolution gap
    names; a census of any reader of a variable's name after resolution
    (monomorphisation, multi-signature dispatch, deferred and
    value-position trait calls, a cached body rechecked). The fit
    condition is this census.
  - `design`(typecheck) and `design`(backend): row MH-1b. Every reader of
    a monomorphic variable matches its `VarRef`; a global's facts are read
    by its `FQSymbol`. Whether a binder map is keyed by spelling or by
    binder identity is the design's choice. Each names the register rows
    its readers fall under.
  - `design`(int): revise expansion qualification §5: stamping at
    read-back with an argument's scope restored; the fixed-point pass that
    returns template-bound symbols to `Enclosing`; heads and qualifier
    scans reading a symbol's scope; a module-phase declaration in a
    macro's output refused, and §5.5's specifier handling withdrawn; the
    rewrite, the read-back, the capture refusal, the syntax predicate and
    census counters C3 to C6 removed; whether to hold a spliced group to
    close the later-sibling case.
  - `design`(frontend): withdraw modules §3.2's scoped specifier.
  - `spec`: what `/expand` and stored forms show for a scoped symbol.
  - `qa`: §3.11, *For `qa`*.
  - `dev`(`stdlib/`), `training`, `docs`: the macros the census counts.
- `qa`, from the Phase 3 measurements: whether a clippy gate holds row
  EL-1's margin (§3.2), and how the R18 census treats the test-only walk
  (§3.5).
