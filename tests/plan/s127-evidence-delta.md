# S127 evidence delta

> **Owner:** `qa`. **Readers:** `sprint`, for the opening state of §1 and §2,
> the register of §8.5 and the handoffs of §10; `arch`, for the attributions
> of §3 and §5 and the parameters of condition 53; the user and `spec`, for
> the census of §7 and the returns of §10; `test`, for the delta of §9.3,
> which §8.7 and §12 state, the second dispatch of §13 and the third of §15;
> `docs` and `dev`, for the suite census of §11.5; `design`, for the intakes
> of §8.
> **Authority:** the [S127 sprint plan](../../sprints/archive/sprint-127.md) and the
> user's rulings in its Notes (2026-12-05 to 2026-12-07), as `spec` recorded
> them: [§8.1.1, §8.6.4, §8.6.5, §8.7.3 and §8.8.3](../../spec/08-modules.md),
> [appendix C §C.7](../../spec/appendix-c-nfr.md),
> [REPL §14.5](../../repl/spec/14-file-watching.md) and
> [appendix D, S127-Q1 and S127-Q2](../../spec/appendix-d-open-questions.md);
> the [S126 closing register](s126-evidence-delta.md#355-the-closing-carry-restated).
> **Checkpoint:** `main` at `66561a42`. §1 to §5 were observed with nothing
> under `src/`, `crates/` or `tests/` differing from it. §6 to §9.1 were
> observed on 2026-12-05 with `test`'s uncommitted cells in `tests/`. §11 and
> §12 were written on 2026-12-07 from source and from probes of the same
> debug binary, with no suite run. §8.7, §9.2's acceptance and §9.3 were
> written on 2026-12-07 from `test`'s focused runs of its uncommitted cells
> and from further probes of that binary, again with no suite run. §8.8,
> §9.3's acceptance, §13 and §14 were written on 2026-12-07 from `qa`'s own run of
> the twelve touched test binaries (1,122 cells) and probes of that binary.
> §11.5 and §15 were written later on 2026-12-07, after the user's rulings on
> S127-Q3 and S127-Q4: §11.5 from an instrumented build of the working tree
> run in a scratch copy, §15 from the recorded rulings and further probes.
> `src/`,
> `crates/`, `stdlib/`, `examples/` and `exemplar/` still equal `66561a42`.

Every observation was made by `qa` on 2026-12-05 on aarch64 Linux: one full
suite run, probes of that run's debug binary in scratch directories with
`--run --no-cache` and no library path, and a scratch crate that links
`cranelisp-types` alone. Nothing was written to the repository but this
document and its declaration.

## 1. The opening suite

`cargo nextest run --no-fail-fast`: **8,943 run, 8,860 passed, 83 failed,
1 skipped, 281 s.** No timeout, signal or leak.

- **No regression.** Each of the 83 failing cells is a carry of the S126
  register. Six cells more than the S126 close ran (8,937): condition 49's
  three reds and three controls.
- **Reconciled by name, through each cell's `// defect:` line.** 82 cells
  carry an unstamped line whose class, locus and sprint match one register
  row, and the row counts match exactly. The 83rd,
  `spec_05_definitions::constrained_clause_nonoverlapping_arity_dispatches_two_instantiations`,
  has no line; its comment names T-NARROW, and it is one of that row's five.
- **No stamped cell is red.**

| Register row | Cells | Locus token on the cells |
|---|---|---|
| 1067 | 2 | `infer.rs::infer_expr` |
| 1071 | 7 of its 9 (§8.4) | `monomorphise.rs::record_successor` |
| 1076 | 15 | `dispatch.rs::try_resolve_trait_method_decl` |
| 1103 | 6 | `dispatch.rs::primitive_for_trait_method` |
| 1074, 1104 | 6, 3 | `traits/impl_check.rs`, `wrong-reject`, S124 |
| 1075 | 9 | `mono_collect.rs::collect_mono_call_sites` |
| T-NARROW | 5 | `crates/cranelisp-typecheck`, `wrong-reject`, S125 (four), and the cell with no line |
| 1073 | 2 | `impl_check.rs::check_pending_trait_impls` |
| 1080 | 4 | `diagnostic-role-swap` |
| 1082 | 4 | `cranelisp-typecheck::resolve_qualified` |
| 1097 | 3 | `crates/cranelisp-typecheck/src/resolve.rs::resolve_named` |
| T-0985 | 6 | `traits/impl_check.rs`, `spelling-keyed-decision`, S125 |
| Display of a file-loaded scheme | 1 | `file-cluster-scheme-publication` |
| 1018 | 5 | `platform-call-owned-argument-release` (four); a backend RC-emission function that no longer exists (one) |
| Condition 48 | 2 | `src/imports.rs::install_exports` |
| Condition 49: D1, D2, D3 | 1, 1, 1 | §3 and §4 |

## 2. The carry, by module and grade

Defects / failing cells. §3 to §5 move D1, retire D2 and add two defects
that have no cell yet.

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` (focus) | 4 / 30 | 4 / 23 | 6 / 20 | 0 / 0 | 14 / 73 |
| `cranelisp-types` (D1; the re-export's qualified face; ACT-1123) | 0 / 0 | 0 / 0 | 3 / 1 | 0 / 0 | 3 / 1 |
| `cranelisp-platform` (1018) | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| `src/` (condition 48, provisional; D3) | 0 / 0 | 0 / 0 | 2 / 3 | 0 / 0 | 2 / 3 |
| **Total** | **4 / 30** | **5 / 28** | **11 / 24** | **0 / 0** | **20 / 82** |

- **The 83rd failing cell held no defect.** It was the D2 cell, which
  asserted an outcome the user ruled against; it is inverted and green (§4).
- **The current register is §8.5.**
- **The sprint plan's focus band reads 15 defects on 74 cells.** It is 14 on
  73: D1 is not a typecheck defect (§3.1). ACT-1123's inside face may
  return one (§5).

## 3. Import and qualified reference: two rules

**The user's observation holds. Access to a name through a module is decided
by two functions with different rules, and access to a private submodule by
a gate on one arm of the import handler. D1 comes from the first split and
D3 from the second. They share a shape and no code: no single edit closes
both.** `arch` reached the same reading independently
([architecture review §1](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s127-architecture-review.md#1-where-names-are-resolved-through-a-module));
its row AC-1 is the convergence.

| | Qualified reference | `import`, `export` |
|---|---|---|
| Decides | `crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates`, the arm for another module | `collect_name`, in `src/imports.rs` at framing; removed by wave 3 |
| Exposures of the spelling it considers | Public ones; failing that, a binding stored under the spelling itself | All |
| Privacy test | The terminal declaration against its home module's subtree | The exposure is public, or the accessor is in the named module's subtree |
| Private submodule | No test | `check_private_submodule_import`, called once, from `handle_import`, after the arm for a names-less import |

Typecheck holds no rule of its own:
`cranelisp-typecheck/src/checker.rs::resolve_qualified_walk` passes every
qualified value, callee and pattern to the first column.

### 3.1 D1: `cranelisp-types`, confirmed

**A short member name is a private exposure with no binding stored under
it. The qualified rule discards private exposures before it asks about the
subtree, then finds no binding.** The S126 attribution to
`checker.rs::resolve_constructor_entry` is refuted.

Fixtures as [S126 §35.1](s126-evidence-delta.md#351-conformance): `p`
declares `(mod c)`, `main` calls `(p.c/run)`.

| `p.c` writes, for `p`'s `(deftype- Box (Bx [:Int v]))` | Result |
|---|---|
| `(p/Bx 42)` (subject) | refused: `module 'p' has no member 'Bx'` |
| `(p/Box.Bx 42)`: the same constructor by its stored key | exit 42 |
| Pattern `(p/Bx v)`; pattern `(p/Box.Bx v)` | refused; exit 42 |
| `(p/Bx 42)` with `deftype` | exit 42 |
| `(p/tm 1)` for the method of `p`'s `(deftrait- Tr (tm [self] Int))` | refused: `module 'p' has no member 'tm'` |
| `(p/Tr.tm 1)`; `(p/tm 1)` with `deftrait` | exit 42; exit 42 |

- **The control that refutes the constructor route:** a private trait
  method fails identically and is no constructor.
- **At the seam.** A scratch crate links `cranelisp-types` only. `p` holds
  `Box.Bx`, exposed as `Bx`; `ResolutionScope::resolve_candidates` is asked
  from `p.c` and from an unrelated `q`.

| Visibility | From | Spelling | Answer |
|---|---|---|---|
| private | `p.c` | `p/Bx` | not found |
| public | `p.c` | `p/Bx` | `p/Box.Bx` |
| private | `p.c` | `p/Box.Bx` | `p/Box.Bx` |
| private | `q` | `p/Bx` | not found |
| private | `q` | `p/Box.Bx` | private, inaccessible |

- **Refuted if** a build with the `Visibility::Public` filter of that arm
  made subtree-aware still refuses the subject.
- **Class** `wrong-reject`, **grade C**, module `cranelisp-types`, owner
  `arch`. From outside, the same cause reports a private member as absent
  under its short name and as private under its stored key.

### 3.2 D3: `src/`, confirmed

**The private-submodule gate is one call in the names-loading arm of
`handle_import`. Nothing else that reaches a module asks.**

`p` declares `(mod- internal)`, which defines `leaf`; `main` imports a name
from `p`.

| `main` | Result |
|---|---|
| `(p.internal/leaf)` (subject) | exit 42 |
| `(import [p.internal [leaf]])`, or `[*]` | refused, naming §8.2.3 |
| `(import [(p.internal pi) []])`, then `(pi/leaf)` | exit 42 |
| `(import [(p.internal pi) [leaf]])`, then `(pi/leaf)` | refused |
| `(import [p.internal [leaf]])`, with nothing in `main` naming `p` | exit 42 |
| A module `x` holds `(export [p.internal [leaf]])`; `main` imports `[x [leaf]]` | exit 42 |
| The subject with `(mod internal)` | exit 42 |

- **The discriminating pair:** rows 3 and 4 are one `import` form of one
  module and differ only in the names list. The gate follows the arm, not
  the form or the module.
- **Row 5:** the gate returns without checking when the declaring parent
  has no table. It is skipped, not deferred.
- **Refuted if** a refusal of row 1 can be produced without adding a check
  outside `handle_import`.
- **Class** `silent-accept`, **grade C**, module `src/`, owner
  `dev`(`src/`). `arch` places the correction in the converged rule, since
  a reference to a loaded module reaches no load site.

### 3.3 Where the two rules disagree

| Case | Import | Qualified | Status |
|---|---|---|---|
| Private function from the subtree | exit 42 | exit 42 | agree |
| Private name from outside | refused | refused | agree; the two diagnostics differ |
| Short member name of a private type or trait, from the subtree | exit 42 | refused | D1 |
| A subtree module's export of an ancestor's private name, from outside | exit 42 | refused, private to `p` | §4 |
| A name the ancestor only imported, from its child | exit 42 | refused, no member | The import is a defect (user, 2026-12-05; spec §8.7.3): `silent-accept`, grade C, `src/`, the rule of §3. Cells: condition 49 (§12) |
| Private submodule from outside | refused | exit 42 | D3 |

## 4. D2: not a defect

**A module that can reach an ancestor's private name may export it, and the
name is then reachable through the exporter by import and by qualified
reference** (user, 2026-12-05; spec §8.7.3). `p.c` exports `p`'s private
`hid`; `main` reaches it through `p.c`.

- **The import route conforms:** exit 42 in three modes
  (`tests/spec_08_modules.rs::s127_private_subtree_export_importable`). The
  S126 cell that required a refusal is inverted into it.
- **The qualified route is a defect:** `(p.c/hid)` is refused as private to
  `p`, while the public twin exits 42. `wrong-reject`, grade C,
  `cranelisp-types`, the same arm as D1: the qualified rule tests the
  terminal's home, so an export cannot grant access (§3 table). Its cell is
  `tests/spec_08_modules.rs::s127_private_subtree_export_qualified`.
- **Two controls stand** in `s126_private_subtree_export_controls`: a glob
  export from the child does not carry `hid`, and a parent cannot export its
  child's private name, because the parent is outside the child's subtree.
- **Condition 49 as written in S126 is withdrawn in two places:** "no
  export makes the name importable" and wrong implementation 4. §6 restates
  it.

## 5. ACT-1123: a defect, attributed

**A qualified dotted member is looked up as one flat key in the written
module. An export of the parent installs no such key, and nothing derives
the member from the parent the qualifier reaches.**
[§8.5.2](../../spec/08-modules.md#852-dotted-names) derives dotted access
from the parent resolving "via import, current-module definition, or
qualified reference", and §8.5.3 combines the two notations, so the
refusal is nonconforming.

`p` defines `(deftype T (MkT [:Int v]))`; `x` holds `(export [p [T]])`.

| `main` | Result |
|---|---|
| `(x/T.MkT 4)` (subject); pattern `(x/T.MkT v)` | refused: `module 'x' has no member 'T.MkT'` |
| `(p/T.MkT 4)` | exit 42 |
| `(import [x [T]])`, then bare `T.MkT` as value and pattern | exit 42 |
| `:x/T` in an annotation | exit 42 |
| `x` exports `[T MkT]`: `(x/MkT 4)`; `(x/T.MkT 4)` | exit 42; refused |
| `x` exports a trait `Tr`: `(x/Tr.tm 1)` | refused the same way |
| Inside `x`: `(x/T.MkT 4)`; bare `T.MkT` | refused, `undefined variable: x/T.MkT`; exit 42 |

- **Export registration is not the cause** (the unknown S126 left): the
  parent reached through `x` yields its member by the bare dotted route.
- **At the seam** (the scratch crate): `x` exposes `T`. `x/T` answers
  `m/T`; `x/T.MkT` is not found; it answers `m/T.MkT` once an exposure
  spelled `T.MkT` is planted in `x`.
- **Entered at design.** `design/typecheck/typecheck.md` §3.5 sends every
  `m/T.C` to the qualified walk alone, which has no notion of a member.
- **Refuted if** the outside subject is refused with the planted exposure
  present in a full build.
- **Class** `wrong-reject`, **grade C** (the home qualifier, the bare
  dotted form and the short name all work). Module `cranelisp-types` for
  the outside face, owner `arch`, to be closed with row AC-1.
- **The inside face is provisional.** It is refused in typecheck before the
  resolver is asked (read in `checker.rs`: an own-module dotted spelling
  counts only parents whose home is the current module). Not observed at
  its seam. If it stands, it is a `cranelisp-typecheck` defect and joins
  the focus band.

## 6. Conditions 49 and 50: delivered and accepted

Each cell is a reproduction of a defect attributed above, or replaces a cell
that asserted a withdrawn outcome. §12 states the cells the rulings added to
conditions 48 and 49. All cells use
`s126_private_subtree_check`: three modes, `main` returning `IO`, each
subject beside its control.

### 49. C-PRIVATE-SUBTREE, restated

**49.** A module in the defining module's subtree compiles and runs when it
imports a private name of an ancestor or writes it qualified, under any
spelling an import accepts. Without an import the bare name is undefined
there. A module outside the subtree is refused on both routes, unless a
module that may reach the name exports it; it is then reachable through the
exporter on both routes. A private submodule's names follow the same rule
on every route that reaches a module. Whatever one route admits, the other
admits.

- **Risk and harm:** a legal program is refused on one spelling and accepted
  on the other, or a private submodule is open to any module that avoids
  the `import` form.
- **Wrong implementations the cells must reject:**
  1. admit a qualified short member name for constructors only;
  2. keep the terminal's privacy test after a public export;
  3. gate a private submodule at a load site, or for the written module
     path only, so an alias or an already-loaded module passes;
  4. S126's 2, 3 and 6, unchanged.

| Cell in `tests/spec_08_modules.rs` | Holds | State |
|---|---|---|
| `s127_private_subtree_export_importable` | `main` importing `[p.c [hid]]` yields 42 | green |
| `s127_private_subtree_export_qualified`, with `s127_private_subtree_export_qualified_public_control` | `main` writing `(p.c/hid)` yields 42. Rejects 2 | red; control green |
| `s126_private_subtree_export_controls` | The public twin, the glob and the parent's export of its child's private name | green |
| `s126_private_subtree_qualified_constructor`, with `s126_private_subtree_constructor_controls` | D1, a private constructor's short name | red; control green |
| `s127_private_subtree_qualified_trait_method`, with `s127_private_subtree_qualified_trait_method_controls` | D1, a private trait's short method name. Rejects 1 | red; controls green |
| `s126_private_submodule_qualified_access_not_allowed_neg`, with `s126_private_submodule_access_controls` | D3, the written path | red; controls green |
| `s127_private_submodule_alias_access_not_allowed_neg`, with `s127_private_submodule_alias_access_controls` | D3, an alias-only import. Rejects 3 | red; controls green |

### 50. C-DOTTED-REEXPORT

**50.** Where `x/T` resolves to a type or trait, `x/T.member` resolves to
that parent's member, in value and pattern position, in every mode.

- **Risk and harm:** a member is unreachable through the module that
  publishes its parent, so a caller must know the parent's home.
- **Wrong implementations:** refuse (today); resolve the value position
  only; resolve a constructor and not a trait method.
- **Fixture properties:** the member's value distinguishes it; the control
  differs only in the qualifier (`p/T.MkT`).
- **Cells:** `s127_dotted_reexport_constructor_value_and_pattern` (two
  legs: the exporter's qualifier in value and pattern, and the home
  qualifier in value with the exporter's in the pattern, so a
  value-position-only correction stays red) and
  `s127_dotted_reexport_trait_method`, both red, with
  `s127_dotted_reexport_constructor_controls` and
  `s127_dotted_reexport_trait_method_control` green.
- **The inside face** (§8.7): `s127_dotted_reexport_inside_qualified_constructor`,
  red, beside `s127_dotted_reexport_inside_bare_constructor_control`. Its
  line names `crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified`.
  ACT-1123 closes when these cells are committed.
- **Owed (§9.3), on the fixture of that cell:**
  - `s127_dotted_reexport_inside_qualified_pattern`: inside `x`, the pattern
    `(x/T.MkT v)` over a bare `(T.MkT 4)` yields 42. Red today: `unknown
    constructor in pattern: x/T.MkT`. It rejects a correction of the value
    position only. Line: `class=wrong-reject
    locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates
    found=S127 owner=/arch`, provisional.
  - `s127_dotted_reexport_inside_qualified_trait_method`: inside `x`,
    `(x/Tr.tm 4)` yields its value. Red today: `undefined variable:
    x/Tr.tm`. It rejects a correction for constructors only. The inside
    constructor cell's line.
  - The control for both is the existing bare-member cell.
- **Which change-set turns which cell:** the outside cells and the inside
  pattern with types' row AC-1; the two inside value cells only after
  typecheck then deletes its own-module dotted arm
  ([typecheck §3.7](../../design/typecheck/typecheck.md#37-own-module-qualified-names),
  *Build*). An inside value cell still red after the types change-set is
  expected, not a regression.

### Token repairs

Delivered: the four `spec_10_io::s124_print_balance_*` cells and
`exemplar_ownership_residue_s116::sudoku_warm_serial_solve_retains_nothing`
carry 1018's attribution to `cranelisp-platform`, and
`constrained_clause_nonoverlapping_arity_dispatches_two_instantiations`
carries T-NARROW's line.

### Acceptance

**§6 is accepted** (`qa`, 2026-12-05). `cargo nextest run --no-fail-fast
--test spec_08_modules -E 'test(/^s12[67]_/)'`: 18 run, 10 passed, 8 failed.

- **Each red fails on its clause.** The six new reds and the two S126 reds
  report, in all three modes: `module 'p' has no member 'Bx'` and `'tm'`
  (D1); `` `hid` is private to module `p` `` (the re-export's qualified
  face); exit 42 where a refusal naming `internal` is required (D3, both
  faces); `module 'x' has no member 'T.MkT'` and `'Tr.tm'` (condition 50);
  `undefined variable: x/T.MkT` (the inside face). None fails in setup.
- **Wrong implementations 1 to 3 of condition 49 each have a cell that
  rejects them** (table above); the fourth restates S126's and was not
  re-read. Condition 50's three are rejected by the two-leg constructor
  cell and the trait-method cell.
- **Not evidenced by these cells:** the bare name undefined in a submodule
  without an import, and the cases the later rulings settled. §12 allocates
  them.

## 7. The ACT-1125 census

**Measured, not estimated: across the 120 `.cl` files of `stdlib/`,
`examples/` and `exemplar/`, option A refuses nothing, option B refuses
nothing, and option C refuses two modules on four pairs. No access answer
changes any existing route.** The corpus holds four same-spelling pairs of
distinct declarations in all, and every one is two members of two types
declared in the same module.

**The rule the user then ruled refuses nothing either** (§7.5): no module
and none of the four pairs, with nothing unassessed.

### 7.1 Counts

Refused modules / conflicting pairs. "Additional" excludes what the
definition/export restriction (condition 48) already refuses.

| Option | `stdlib` (66 files) | `examples` (44) | `exemplar` (10) | Combined |
|---|---|---|---|---|
| A: candidate sets, with the definition/export restriction | 0 / 0 | 0 / 0 | 0 / 0 | **0 / 0** |
| B: A plus identical unconstrained schemes, additional | 0 / 0 | 0 / 0 | 0 / 0 | **0 / 0** |
| B, unassessed (a constrained, grouped or unresolved scheme in a value pair) | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| C: one terminal per spelling and category, additional | 0 / 0 | 1 / 2 | 1 / 2 | **2 / 4** |

- **B's narrower and broader boundaries are also zero:** limited to
  explicit imports, 0; widened to any pair whose types unify, 0 (the four
  pairs have disjoint types).
- **Condition 48's baseline is zero**, by two independent methods: this
  census, and `design`(int)'s reading of every `export` form against
  `/list` ([module-load drive §4.1](../../design/int/s127-module-load-drive.md#41-condition-48s-refusals-in-the-corpus-zero)).

The four pairs, all `derived member | derived member`, value category, plain
schemes:

| File | Spelling | Candidates | Bare uses | Other uses |
|---|---|---|---|---|
| `examples/13-ctor-disambiguation.cl` | `Some` | `Maybe.Some : (Fn [a] (Maybe a))`, `Perhaps.Some : (Fn [a] (Perhaps a))` | 0 | 3 dotted |
| `examples/13-ctor-disambiguation.cl` | `Addr` | `Customer.Addr : (Fn [Int] Customer)`, `Network.Addr : (Fn [Int] Network)` | 0 | 3 dotted |
| `exemplar/web.cl` | `body` | accessors `Request.body`, `Response.body` | 0 | 0 |
| `exemplar/web.cl` | `fd` | accessors `Connection.fd`, `Listener.fd` | 0 | 0 |

- **What C costs here.** Lesson 35 exists to teach this disambiguation, so
  C removes its subject. `exemplar/web.cl` would rename two fields of types
  whose shape the `web` platform's schema also states. Not measured further.
- **Usage classes over the corpus:** unused overlap 2, canonical-only use
  2, type-selected bare use 0, unresolved use 0.
- **No overlap has any other origin.** No pair involves a named import, a
  glob, an export, the prelude or a local definition. No pair crosses
  categories (type against constructor, macro against function).
- **Controls, counted and never refused:** 199 spellings reach one terminal
  both through a module's own table and through the prelude and deduplicate
  (`stdlib` 174, `examples` 25, `exemplar` 0).

Access answers (S127-Q1 questions 1 to 4), routes in the corpus:

| Question | Routes found | Newly refused | Newly allowed |
|---|---|---|---|
| 1. A child naming a name its ancestor only imported | 0 | 0 | 0 |
| 2. A private submodule reached from outside its declarer's subtree: by `import` or `export`; by qualified reference | 0; 0 | 0 | 0 |
| 3. A private submodule loaded while its declaring parent is not | 0 of 27 private submodules | 0 | 0 |
| 4. Glob specs | 16 glob imports, each of `primitives` or `macros`; 0 glob exports | 0 | 0 private additions |

- All 27 private submodules are `stdlib` test children, each loaded with
  its parent.
- Question 4, current membership: `primitives` exposes 83 public names and
  `macros` 23. Neither has an importer in its subtree, so broadening adds
  nothing under either reading of question 1.

### 7.2 Method

- **Instrument:** [`s127-census/instrument.patch`](s127-census/instrument.patch),
  applied to an export of `66561a42` in a scratch directory and built with
  its own target directory. Nothing in the repository was built or changed.
  - After a `--run` module load completes, and before the program runs, the
    session writes every module's exposures (`SymbolTable::all_name_candidates`:
    spelling, terminal identity, visibility), its `import` and `export`
    specs, its prelude-fallback bit, and each terminal's category, origin
    and scheme with variables lettered by first occurrence. Then it exits.
  - `resolve_candidates_with_prelude` logs each answered lookup: module,
    spelling, span and terminals.
- **Runs** ([`run_census.py`](s127-census/run_census.py)), each `--no-cache
  --run`, under the corpus's own isolation:
  - `stdlib`: one probe per non-test module, `(import [M [*]])` with
    `CRANELISP_LIB` set to the library, as `tests/stdlib_conformance.rs`
    does, and one probe with the implicit prelude. Test children load with
    their parents.
  - `examples`: each of the 39 entries from `examples/`, with no
    `CRANELISP_LIB`, as `tests/examples.rs` does.
  - `exemplar`: each file as an entry, with `CRANELISP_LIB` set to the
    library.
- **Classification** ([`analyse.py`](s127-census/analyse.py); output in
  [`census-report.txt`](s127-census/census-report.txt)). A spelling's
  candidate set in a module is its own table's candidates and, with the
  fallback bit on, the prelude's public ones, deduplicated by terminal, as
  the resolver forms it. A pair is two distinct terminals of one set.
  - **A:** one terminal is the module's own definition under that spelling
    and the other a public exposure of a different terminal.
  - **B:** both are values with a single unconstrained, fully quantified
    scheme and the two schemes are equal after lettering.
  - **C:** both can occur in one syntactic position: value, type, trait or
    macro.
- **Coverage:** all 120 files were assessed, and a module loaded by several
  runs gave the same exposures in each. One run did not compile:
  `exemplar/serve.cl` as its own entry, which needs the platform its
  importer declares. It is assessed through `main.cl`.

### 7.3 What the instrument detects

[`fixtures.py`](s127-census/fixtures.py) plants each case; the same scripts
classify them.

| Planted | Classified |
|---|---|
| Two globs, identical types, unused | B refused, C, `unused`, `import:glob` |
| Two named imports, `Int` and `Float` types, called bare | B kept, C, type-selected, `import:named` |
| One terminal by two paths | no pair (control) |
| A definition beside an export of another terminal | A |
| A definition beside an import, called qualified only | B refused, canonical-only |
| An accessor beside a trait method | C; B unassessed (constrained) |
| A constructor beside a type | cross-category; not C |
| A macro beside a function | cross-category; not C |
| A definition beside a prelude name | B refused, origin `prelude` |
| Two polymorphic `(Fn [a] a)` | B refused |
| A single import | no pair (control) |
| An ambiguous bare call | reported unassessed, not zero |
| A child importing its ancestor's import | question 1, one route |
| A private submodule exported and referenced from outside | question 2, one of each |
| The same with `(mod internal)` | none (control) |
| A child's glob export of its ancestor | question 4, one private addition |

### 7.4 Limits

- **The test suite's fixtures are not in the census.** They exercise these
  rules on purpose. The suite run under each built rule is their census.
- **The use log sees the resolver's seam only.** Candidate reads in
  the expander's qualification rewrite of that time (removed in S130),
  `crates/cranelisp-typecheck/src/builtins.rs` and
  `src/process_form/dependency.rs` bypass it. That can only affect the
  usage classes. The two `unused` pairs were also confirmed by reading
  `exemplar/web.cl`.
- **C's category boundary is as the study states it.** A macro beside a
  function, and a type beside a trait, are reported separately and are both
  zero here, so the count does not depend on where that boundary falls.
- **The corpus is small in overlap.** Zero refusals measures today's
  library and lessons. It does not measure what users would write under
  each option, nor the operator composition §8.6.4 motivates, which no
  corpus file uses.

### 7.5 The rule as ruled

**Spec §8.6.4 as ruled on 2026-12-06 refuses 0 modules on 0 pairs across
the 120 files, with 0 pairs unassessed.** The rule compares inferred,
generalised schemes on type structure, disregards bounds, and refuses on
any one unifying pair of constituent signatures. None of §7.1's three
options was that rule.

| | `stdlib` (66 files) | `examples` (44) | `exemplar` (10) | Combined |
|---|---|---|---|---|
| Same-spelling pairs of distinct value declarations | 0 | 2 | 2 | 4 |
| Refused as ruled, modules / pairs | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Unassessed pairs | 0 | 0 | 0 | 0 |

- **Why it is zero.** A pair must first share a spelling in one module
  scope, and the corpus holds four such pairs. Each is two constructors or
  two accessors of two nominal types, which do not unify: `Some` and
  `Addr` in `examples/13-ctor-disambiguation.cl`, `body` and `fd` in
  `exemplar/web.cl`. A trait method's bound-free type would unify with many
  functions, but no function in the corpus shares a spelling with one in
  any scope.
- **Method.** No build and no run of the compiler on the corpus:
  `analyse.py` classifies the dumps the instrumented build wrote on
  2026-12-05, which hold every exposure and each terminal's published
  scheme. The classifier renames the two schemes apart and unifies them
  structurally with an occurs check; a variable binds any type, and a
  variable in constructor position binds a constructor. A multi-signature
  declaration contributes each clause. The three corpora's `.cl` files
  equal the checkout's.
- **Detection, both legs** (planted with the instrumented build, compile
  only; `fixtures.py`):

  | Planted | As ruled |
  |---|---|
  | Differing bounds on one shape | refused |
  | `(Fn [a] a)` beside `(Fn [Int] Int)` | refused |
  | Two multi-signature definitions sharing one clause type | refused |
  | The same with no clause type shared | kept |
  | Two traits' methods of type `self -> Int` | refused |
  | A higher-kinded method beside a concrete function of its shape | refused |
  | An accessor beside a trait method | refused |
  | Unannotated definitions whose bodies infer `Int` and `Bool` parameters | kept |
  | `[] -> Int` beside `[Int] -> Int`; `Int` and `Float` operators | kept |
  | A definition beside an export of disjoint type (condition 48 only); a constructor beside a type; a macro beside a function | kept |

- **Limits.** §7.4's apply. The count is of the corpus as written: it does
  not measure the test suite (§11.4), nor programs users would write. A
  scheme is read as the dump printed it, so a type the printer abbreviates
  the same for two declarations would be compared as equal; none of the
  four pairs depends on that.

## 8. Phase 3 intake from `design`

Each item was verified with probes of the `66561a42` debug binary in scratch
directories (`--run --no-cache`, no library path), beside a control.

### 8.1 A type or trait declared later in the file: defect, grade B

**A declaration that names a type or trait declared later in the same
cluster is refused.** [Spec §5.13.1](../../spec/05-definitions.md#5131-functions-types-traits-and-implementations)
lets functions, types, traits and implementations of one cluster refer to
each other freely.

| Earlier form names a later declaration in | Result | With the declaration first |
|---|---|---|
| A `defn` signature: `(defn f [:Token t] …)` | refused: ``unknown type `Token` `` | exit 42 |
| A `deftype` field | refused, the same | exit 42 |
| An `impl` target | refused, the same | exit 42 |
| An `impl`'s trait | refused: `unknown trait: Val` | exit 42 |
| Two types that name each other | refused: ``unknown type `B` `` | no order compiles |
| A function body (`(Tok 42)` before `deftype`) | exit 42 | |
| A trait method's result type | exit 42 | |

- **Grade B:** mutually recursive types have no order that compiles, so
  the reordering workaround does not reach them. Class `wrong-reject`,
  module `cranelisp-typecheck`, focus.
- **Mechanism, provisional.** `design` reads Pass 1 as one sweep in form
  order ([typecheck §5](../../design/typecheck/typecheck.md#5-pipeline-inside-check_forms)).
  The last two rows are the sibling cases that already pass. The seam was
  not observed by `qa`. **Refuted if** the tiers are built and a row above
  still refuses.
- **Why no cell caught it:** §5.13.1's cells are function-to-function and
  implementation-body references. No fixture places a written type before
  its declaration.
- ACT-0985 item 2 is the macro-expanded face of the third row.

### 8.2 Import or export through an export mount: defect, grade C

**`(import [a.str [split]])` is refused as `module 'a.str' not found`
where `a` holds `(export [(cs str) [other]])`.** `export` is refused the
same way. [Spec §8.4.4](../../spec/08-modules.md#844-module-mounting-on-export)
gives this import as its example.

- **Control:** `(a.str/split)` from the same `main` exits 42.
- Class `wrong-reject`, grade C (the home module can be imported), module
  `src/`. Locus `src/process_form/dependency.rs::handle_import`,
  provisional: `design`(int) reads the mount step as present only on the
  qualified route ([module-load drive §1.2](../../design/int/s127-module-load-drive.md#12-the-asker)).
  This is that section's falsifier, and a cell is owed.

### 8.3 ACT-0985

| Item | Today | Classification |
|---|---|---|
| 1. Two `impl` forms for one pair in one cluster | accepted; the later form wins (exit 42) | Defect, `silent-accept`, grade C, typecheck ([spec §5.4.5](../../spec/05-definitions.md)) |
| 2. An `impl` an expanded `begin` places before its type | refused | A face of §8.1; its cell asserts the superseded refusal |
| 3. A higher-kinded method whose constructor variable occurs only in its result | accepted at the declaration | Defect, `silent-accept`, grade C, typecheck ([spec §7.2.2](../../spec/07-traits.md#722-method-signatures)) |
| 4. A constrained non-`Self` method variable held abstract in an impl body | not constructable | §8.6 |

### 8.4 Leads

| Lead | Observed | Disposition |
|---|---|---|
| 1080: `if` condition | `(if 1 42 0)` reports `expected primitives/Int, got primitives/Bool` | Confirmed, the same defect. Cell owed |
| 1080: value annotation | `(let [x :Float 1] …)` reports `expected primitives/Int, got primitives/Float` | Confirmed. Cell owed |
| 1080: application | `(f 1)` for `[:Float x]` reports `expected Float, got Int` | Correct; the existing control |
| 1097: a user type named `Float` in a trait signature | refused: `expected primitives/Float, got main/Float`. Named `Flt`: exit 42. In a `defn` signature: exit 42. Written `main/Float`: exit 42 | Confirmed, a second face of 1097: `wrong-reject` beside the carried `silent-accept`. Stays grade C, since qualifying is a workaround. Cell owed |
| File-loaded scheme: an importer's call with no implementation | `(add2 "a" "b")` through an import is refused by a type error, `no impl of trait m/Combine for type String`, in an expansion frame, located at the whole `defn` | **Not regraded.** No codegen error was reproduced. The diagnostic is wrong-layer, which is grade C already. `design` names the shape that reaches codegen, or the claim is withdrawn |
| 1071's cause | Not re-observed by `qa`. `design` states the mechanism and its control ([monomorphisation §3.7](../../design/typecheck/monomorphisation.md#37-cross-module-body-recheck-scoping)) | Module and grade unchanged. The locus token is off `record_successor` on all nine cells |
| 1071's cell count | **Nine cells carry it, and its two `--link` cells are not deterministic.** Four consecutive runs of the nine: `s124_1071_subject_link` passed in all four and `s124_1071_dispatch_link` in three; `test`'s run had `subject_link` red and `dispatch_link` green; the opening run had seven red. The six `--run` and REPL cells and `back_edge_link` were red every time | The register counts nine cells, seven to nine red in a run. A linked executable that calls through the unset slot sometimes runs, so a green `--link` cell here is not conformance. `design`(typecheck) says whether §3.7 explains it |
| 1104's cause | `src/bootstrap.rs` seeds `primitives/Vec` with `type_params: vec![]`; `crates/cranelisp-typecheck/src/resolve.rs` carries the annotation carve-out that compensates | Confirmed at source. Entered in `src/`; one change-set with typecheck's carve-out |
| 1103 and spec §7.4.2a | `crates/cranelisp-typecheck/src/traits/dispatch/tests.rs` held a test of the short-circuit 1103 removes (`trait_qualified_primitive_operator_collapses_to_builtin`, replaced in wave 4 part B) | A module test of a mechanism, cited as coverage. `dev`(typecheck) replaces it in 1103's change-set with one that observes dispatch through the implementation; `qa` re-cites then |

### 8.5 The register

Defects / cells that carry them, after §6, §9.1 to §9.3 and the four
intakes. The register counts cells that exist, on the row whose `// defect:`
line they carry. A red for a ruling that is not built is not a defect and
is counted apart, below.

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` (focus) | 4 / 40 | 4 / 39 | 10 / 36 | 0 / 0 | 18 / 115 |
| `cranelisp-types` | 0 / 0 | 0 / 0 | 3 / 5 | 0 / 0 | 3 / 5 |
| `cranelisp-backend` | 2 / 10 | 0 / 0 | 0 / 0 | 0 / 0 | 2 / 10 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| `src/` | 1 / 2 | 1 / 3 | 3 / 31 | 2 / 6 | 7 / 42 |
| Unplaced (§8.6, ACT-0985) | 0 / 0 | 0 / 0 | 1 / 0 | 0 / 0 | 1 / 0 |
| **Total** | **7 / 52** | **6 / 47** | **17 / 72** | **2 / 6** | **32 / 177** |

- **typecheck.** A: 1067 (10), 1071 (9), 1076 (15), 1103 (6). B: 1074 (6),
  T-NARROW (9, with condition 54's four helper-last cells), §8.1 (11), 1075
  (13, §8.8; grade B again). C: 1073 (2), 1080 (8), 1082 (4), 1097 (5),
  T-0985 (6), the file-loaded scheme (1), ACT-0985 items 1 and 3 (2 each),
  ACT-1123's inside face (3), T-MSIG (3, §8.7).
- **`cranelisp-types`.** D1 (2), the re-export's qualified face (1),
  ACT-1123's outside face (2).
- **`cranelisp-backend`.** A: the direct-call tail (4, §13.1); the import
  by name (6, §13.2; its REPL leg of the intrinsic cell is green today).
- **`src/`.** A: the unreferenced deep file (§8.6; 2). B: 1104 (3). C:
  condition 48 (11), D3 with the child's import of its parent's import (14),
  §8.2 (6). D: a generated `defmacro`'s diagnostic (§8.7; 1); a
  module-phase declaration accepted inside a `begin` (§15.5, §15.11; 5).
- **Reds that are no defect: 89 before §15, 117 with its 28.** They assert rulings that are not built:
  condition 51 with §11.1's rewrites and §13.4's renamed pair (41),
  condition 52 (22), condition 53 beyond the limit (16) and condition 55
  (10).
- **A full run should show 258 to 260 failing cells:** 171 of the 172
  carried and 89 for unbuilt rulings; 1071's two `--link` cells pass in
  some runs (§8.4). Not observed: no suite run was made after `test`'s
  deliveries. `qa`'s focused runs cover fourteen binaries. The census run
  of §11.5 is an instrumented scratch copy and is not that observation.
  §16 is: 292 observed on 2026-12-08 against 291 to 293 with §15's cells.
- **After wave 1 (§17):** 18 of these cells are green, and one defect is
  added with its cell allocated: 33 defects.
- **Reconciliation with the third intake's 29 on 154:** two backend defects
  (10 cells); 1075's wrong-callee and arity cells (4), condition 50's
  inside faces (2), T-MSIG's clause-order cell (1) and the generated
  `defmacro` cell (1).

### 8.6 ACT-0985 item 4 and the S127 Phase 3 second intake

**Item 4 cannot be constructed, so it takes no cell and goes to `spec`.**
`test` found no legal spelling for a constrained non-`Self` variable in a
trait method signature: `:Disp y`, `:main/Disp y`, `:(Disp a) y` and
`:Disp :a y` are each refused before any body is checked, while `:a y`
there and `[:Disp y]` on a `defn` compile.

- **The question is the user's:** may a method signature constrain a
  non-`Self` variable? Spec §3.9.2 names no position where the annotation
  is unavailable, and no text grants it to method signatures.
  [ACT-0985](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0985-typecheck-forward-reference-and-hkt-intake.md)
  now carries only this, addressed to `spec`.
- **A defect stands under either answer,** grade C, typecheck,
  provisional. If the form is legal it is a wrong reject. If not, the
  refusal names an empty module (``from module `` ``) and an internal
  placeholder (`<trait-bounds>`). Its cell follows the ruling, which
  decides what the cell requires.

**An unreferenced deep file ends a REPL session: defect, grade A.**
Reproduced on the `66561a42` debug binary. The project directory holds only
`deep.cl`, one function returning a 64-level quoted list, which nothing
imports.

| Project directory | `(primitives/add-i64 1 2)` then `/quit` |
|---|---|
| `deep.cl`, 64 levels (subject) | prints `3`, then `error: stack exhausted`; exit 139 |
| The same with `RUST_MIN_STACK=67108864` | prints `3`; exit 0 |
| `deep.cl`, 4 levels | exit 0 |
| Empty | exit 0 |

- Class `stack-overflow`, the class of 1067, with a face 1067's cells do
  not have: the user's program never names the file. Grade A: the process
  ends on a signal.
- **Module `src/`, provisional.** `design`(int) places it on the background
  index's nice worker and its 2 MiB stack
  ([concurrency architecture](../../design/int/concurrency-architecture.md)).
  The stack control is consistent with that and does not say which walk
  overflows. **Refuted if** the subject still ends on a signal with the
  index disarmed.
- A larger stack moves the depth; it does not remove the failure.

**Row SH-1's codegen-failure falsifier is `dev`(`src/`)'s module test, not
a solution cell.** The observable is a shell left in the trait home's live
table after a cluster that typechecks and then fails in codegen.

- No legal program is known to pass typecheck and fail in codegen, and the
  plan does not manufacture invalid-language triggers for internal
  failures ([plan](PLAN.md)). The one candidate, the file-loaded scheme's
  importer call, did not reach codegen (§8.4).
- `dev` injects the codegen failure at the staging owner and reads the
  trait home's table, with the other staging-owner rows of
  [conformance recovery §2.4.1](../../design/int/s117-conformance-recovery.md).
  That layer cannot show the REPL consequence. 1073's two cells show it for
  the typecheck-failure path and stay the acceptance evidence.
- SH-1's grade is measured at the module layer when that test exists, and
  asserted for the composed path. If a legal program that fails in codegen
  appears, it becomes the cell.

### 8.7 Third intake: `test`'s delivery and the design returns

Each row was probed on 2026-12-07 on the `66561a42` debug binary in a
scratch directory (`--run --no-cache`, no library path), beside the control
named.

**T-MSIG. A multi-signature candidate is tried on its first clause only:
defect, grade C.** `m/f` has clauses `[Int]` and `[Int Int]`; `n/f` has
`[Bool]` and `[Bool Bool]`; `main` imports both.
[Spec §8.6.5](../../spec/08-modules.md#865-use-site-selection-and-ambiguity)
rule 3 selects by ordinary argument constraints, and the two declarations
do not overlap.

| `main` | Result |
|---|---|
| `(f 0 0)` (subject); `(f true false)` | refused: `no matching declaration for 'f'; considered: m/f, n/f` |
| `(f 0)`; `(f true)` | exit 1; exit 3 |
| `(m/f 0 0)` | exit 2 |
| `(f 0 0)` with `m` imported alone | exit 2 |
| Both modules with the binary clause written first: `(f 0 0)` | exit 2 |
| The same order: `(f 0)` | refused: `expected (Fn [primitives/Int] primitives/Int), got primitives/Int` |
| Two single-signature binary functions: `(f 0 0)` | exit 2 |

- **The discriminating pair:** rows 1 and 5 differ only in clause order, and
  the call that fails moves with the first clause.
- **At the seam** (read, not run):
  `crates/cranelisp-typecheck/src/candidate_selection.rs::candidate_is_compatible`
  instantiates one scheme for a candidate, the entry's own, and never a
  family's later clauses.
  [Use-site selection §5.2](../../design/typecheck/use-site-candidate-selection.md#52-application-constraints-including-auto-curry)
  gives overload-group candidates the existing clause compatibility, so the
  source is narrower than its design.
- **Refuted if** a build whose trial covers every clause still refuses the
  subject.
- **Class** `wrong-reject`, **grade C** (qualifying the call works), module
  `cranelisp-typecheck`, focus.
- **Why no cell caught it:** every cell with several candidates pairs
  single-signature declarations. Condition 51's any-constituent control is
  the first to pair two families.

**1075 has a face that runs the wrong function.** With a local definition
as the second candidate, `--run` calls the local function where the imported
polymorphic one was selected. Both programs below are legal: the two
declarations do not overlap. §8.8 attributes the face to two defects.

| `m` | `main`, after `(import [m [f]])` | Result |
|---|---|---|
| `(defn f [:(primitives/Vec a) x] (primitives/vec-len x))` | `(defn f [:primitives/Int x] (primitives/add-i64 x 100))`, then `(f [1 2])` (subject) | a value that is not 2 and differs between runs (20, 52, 148): the local body ran on the vector's address |
| The same | The same at the REPL | `codegen error: undefined function: f` |
| The same | The local definition named `g` | 2 |
| The same | `(m/f [1 2])` | 2 |
| `[:(primitives/Vec primitives/Int) x]` | As the subject | 2 |
| `(defn f [x y] 1)` | `(defn f [:primitives/Int x] 2)`, then `(f true false)` | refused in codegen: `Verifier errors` |

- **The same three factors as 1075:** a polymorphic candidate, a contested
  bare spelling and a bare call. Each control removes one and passes.
- **Why no cell caught it:** 1075's cells pair two imports, which fail
  loudly. None paired an import with a local definition.

**1067 is every nesting shape.** 100 levels of any shape below end the
process with `stack exhausted`. Each 100-level form passes with
`RUST_MIN_STACK=67108864` and still fails with the main thread's stack
unlimited, so the walk that overflows runs on a spawned thread with a fixed
stack.

| Shape | Deepest passing of 16, 32, 48, 64, 100 |
|---|---|
| Application | 48 |
| Vector literal, `let`, `fn`, `if` | 64 |
| Quoted list | 16 |
| A type annotation on a parameter, with no value | 100 |
| A flat quoted list of 400 elements | fails; passes with the larger stack |
| A macro result built by an imported helper | 8 passes, 60 fails |

- **One defect, class `input-depth-stack-exhaustion`.** The stack control
  holds for every row. Which walk overflows for each shape was not
  observed, so the locus token stays 1067's and the stage stays provisional.
  `design`(frontend) reads the quoted list's cost as its lowering.
- **`test`'s annotation cell does not test an annotation.** Its fixture
  pairs the annotation with a vector of the same depth, and the vector is
  what fails. An annotation alone passes at 100.
- **The macro-result row** passes at 100 and at 500 levels with the larger
  stack. At 2,000, which is past the limit, it fails with both stacks
  raised.

**A diagnostic in a generated `defmacro` names no written form: defect,
grade D.** ``(defmacro bad [] `(defmacro k [] (let [x] x)))``, then `(bad)` on
line 3 of a four-line file.

| Program | Diagnostic |
|---|---|
| The subject | `a.cl:5:1`, span `1000056..1000056`, with no `in expansion of` |
| The `defmacro` written directly | `a.cl:1:22` |
| A macro that expands to the malformed `let` | `a.cl:3:1 … in expansion of` its form |

- [Spec §9](../../spec/09-macros.md) points an error from expanded code at
  the macro's call. `design`(int) read the cause: `macro_clause` builds the
  clauses without the re-anchoring transform
  ([load drive §6.1](../../design/int/s127-module-load-drive.md#61-the-two-walks-that-count-before-the-gate)).
  **Refuted if** routing that build through the transform leaves the
  subject unlocated.
- **Class** `unanchored-expansion-diagnostic`, added to the vocabulary: a
  diagnostic raised on macro-expansion output leaves through a build site
  that does not re-anchor it, so it reports a synthetic offset and no
  written form. Class the build site. `qa` added the row to the
  vocabulary in `tests/AGENTS.md`, which assigns that edit to `qa`. Module
  `src/`.
- **The second site was not reproduced.** A malformed form before a
  generated `defmacro` in one `begin` is re-anchored today.

**ACT-1123's inside face: confirmed, `cranelisp-typecheck`.** Inside `x`,
which re-exports `p`'s `T` and `Tr`:

| Body in `x` | Result |
|---|---|
| `(x/T.MkT 4)`; `(x/Tr.tm 4)` | refused: `undefined variable` |
| Pattern `(x/T.MkT v)` | refused: `unknown constructor in pattern: x/T.MkT` |
| Bare `T.MkT`, `Tr.tm` | exit 4 |
| `x` declares its own `U`: `(x/U.MkU 4)` as value and pattern | exit 4 |

- **The control is the parent's home:** only a re-exported parent fails.
  `design` read the cause as the own-module dotted arm, which counts only
  parents whose home is the current module
  ([typecheck §3.7](../../design/typecheck/typecheck.md#37-own-module-qualified-names)).
- **The value faces close in two change-sets:** row AC-1's rule 5 in types,
  then typecheck's deletion of that arm. The pattern face never reaches the
  arm and closes with types alone (`design`'s reading; not observed).
- The locus token is `checker.rs::normalize_self_qualified`, no longer
  provisional.

**Observed, and no defect is registered:**

- **Release of a deep value recurses.** A program that builds a 200,000-level
  nested value at run time and drops it ends with `stack exhausted`; so does
  a 2,000,000-element list of a user type. A loop of the same length that
  does not nest passes, and both pass with the main stack unlimited.
  [Spec §12.7.5](../../spec/12-runtime.md#1275-error-message-format) permits
  stack exhaustion and the cause line is printed. Whether releasing a long
  linked value must run in bounded stack is a question for `spec`. It
  bounds condition 53's macro-result cell (§12).
- **The overlapping pair misbehaves today** where a use fits one candidate:
  `--run` runs the local function and the REPL reports a codegen error.
  §8.6.4 refuses that pair, so the state ends with condition 51, and 1075's
  new cells hold the legal sibling.

### 8.8 Fourth intake: the 1075 chain, a host import by name, and two cells that passed

Observed by `qa` on 2026-12-07 on the `66561a42` debug binary: one run of
the twelve touched test binaries (1,122 cells: 949 passed, 173 failed), and
probes in scratch directories beside the control named.

**1075 is two defects, one in each crate, and both seams were observed.**
`design` traced the chain from source
([monomorphisation §3.1](../../design/typecheck/monomorphisation.md#31-components);
[compile-to-module §19.1](../../design/backend/compile-to-module.md#191-the-faults)).
`qa` ran the wrong-callee subject of §8.7 and its renamed-local control
with `CRANELISP_CODEGEN_DUMP=*`:

| Step | Design's reading | Subject | Control (the local named `g`) |
|---|---|---|---|
| Typecheck collects the selected callee | The collector checks that a verdict exists, then re-resolves the written name, which is contested, and mints nothing | The unit holds no function for `m/f` | The unit holds the instance `(m/f [(primitives/Vec primitives/Int)] primitives/Int)` |
| The backend emits the call | An entry with no slot falls to a tail that looks the written name up in the unit | `main` declares a `colocated` function and calls it directly | `main` calls through a slot (`call_indirect`) |

- **The earlier mechanism is withdrawn.** §8.7 and the S124 record read 1075
  as a carrier that is not written. The carrier is written; the instance is
  not minted.
- **1075, `cranelisp-typecheck`: the missed instance.** Class
  `spelling-keyed-decision`, locus
  `crates/cranelisp-typecheck/src/program/support.rs`:
  the shared guard answers only whether a verdict exists, so each collector
  decides by the spelling. **Grade B**, as before §8.7: by itself the defect
  refuses a legal program in codegen. **Refuted if** a build whose
  collectors read the verdict's identity leaves a 1075 cell red.
- **The direct-call tail, `cranelisp-backend`: grade A.** Class
  `spelling-keyed-decision`, locus
  `crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call`. It
  turns typecheck's miss into a call of another function, on a heap pointer
  where a scalar is declared, and makes the modes disagree. **Refuted if** a
  build without the tail still runs the local function on the subject.
- **Thirteen cells carry 1075's line:** the six `s124_1075_polymorphic_*`
  subjects of `tests/spec_08_modules.rs`, the three
  `s124_1065_prelude_bind_*` cells of `tests/spec_10_io.rs` (a user `bind`
  beside the prelude's), the three wrong-callee cells and the repaired
  arity cell. They require the selected value, so they turn green with
  typecheck's correction and stay red through the backend's alone. The
  six `s124_1075_*` controls are green and carry no line.
- **The backend defect's cells are §13.1's.**

**A host import by bare name binds a function of the unit: defect, grade A.**
Reported by `arch`
([keyed consumption §1.3](../../design/arch/backend-keyed-consumer.md#13-the-backend-reader))
and reproduced:

| REPL input, `--no-agent` | `/clif` of the definition | `(primitives/vec-len (NAME []))` |
|---|---|---|
| `(defn discover-tests [v] (primitives/discover-tests v))` (subject) | `fn0 = colocated`, called directly | `error: stack exhausted`, exit 139 |
| `(defn wrapper-dt [v] (primitives/discover-tests v))` | `fn0`, not `colocated` | `:primitives/Int 0`, exit 0 |

- **The control differs in the definition's name only,** and the seam shows
  the difference: the subject's call is bound inside the unit.
- **Mechanism, `arch`'s reading, not observed by `qa` beyond the `/clif`
  line:** the host import and the unit's function are declared in the
  Cranelift module under one bare name, and the second declaration merges
  into the first. **Refuted if** a build that declares host imports under a
  key no unit function can take still compiles the subject to a call of
  itself.
- **Class** `spelling-keyed-decision`, **grade A** (the session ends on a
  signal), module `cranelisp-backend`. Locus
  `crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call`,
  the by-name declaration `design`(backend) names
  ([compile-to-module §19.1](../../design/backend/compile-to-module.md#191-the-faults)).
  It is not a 1075 cell: no candidate selection and no template is
  involved.
- **Reach of the import route, swept.** At the REPL, a wrapper named after
  each of the 63 functions of `primitives` was compiled beside the same
  wrapper under another name, and the two `/clif` listings compared. Only
  `discover-tests` binds inside the unit. Eight wrappers did not compile
  under either name and were not compared: `bind`, `pure`, `race`,
  `select` and the four `vec-` operations. Under `--run`, wrappers
  named `vec-len` and `vec-push` yield the right value. `discover-tests` is
  refused outside the REPL (`available only in the REPL`), so the subject
  has no `--run` or `--link` face, and no batch face of this route was
  found.
- **The reverse order is reachable, and refuses a legal program: the same
  defect, a grade C face.** A unit function named after a catalog
  intrinsic, in a program that pushes onto a vector nine times (11 is
  required):

  | Definition | `--run` | REPL |
  |---|---|---|
  | `(defn wrapper-ctl [:primitives/Int a :primitives/Int b] 0)` | 11 | 11 |
  | `(defn vec-push-grow [:primitives/Int a :primitives/Int b] 0)`, the intrinsic's signature | refused: `'vec-push-grow' is defined in this module, not an intrinsic` | 11 |
  | `(defn vec-push-grow [:primitives/Int a] 0)` | refused: `failed to declare function 'vec-push-grow'` | refused, the same |

  No user code ran in an intrinsic's place: the intrinsic call's linkage
  check refuses first. The modes disagree on the second row.
- **A unit function spelled like a synthesised wrapper is refused: a third
  face, grade C.** `f` is passed as a value in `main` at bytes 222 to 223,
  and the file also defines `__wrap_f_main__222_223__` with the wrapper's
  two parameters: `Duplicate definition of identifier:
  __wrap_f_main__222_223__`. With one parameter: `failed to declare wrapper
  function`. The same definition named `decoy-ctl`: exit 42. Local names
  collide with each other as well as with imports, as
  [§19.4](../../design/backend/compile-to-module.md#194-imports-cannot-bind-a-unit-function)
  reads. The lambda spelling was not probed.
- **Not probed:** the platform direct-extern arm. It imports a platform's
  mangled symbol, and `qa` did not establish that a legal definition can
  spell one. `dev`(backend)'s unit cell holds that arm (§13).
- **Why no cell caught it:** no fixture names a definition after a
  host-promised primitive it calls.

**Two cells `test` expected red passed, and both pass for the wrong
reason.** Each requires the process value 1, and a refused compile also
exits 1. `qa`'s allocation chose the value; the cells assert the exit
status alone.

| Cell | Its program on the debug binary | Why it passes |
|---|---|---|
| `s127_polymorphic_import_beside_local_by_arity` | `Verifier errors`, exit 1 (§8.7's last row, reproduced with the cell's own local body) | exit 1 is read as the value 1 |
| `s127_multi_signature_candidates_select_by_any_clause`, unary leg | `expected (Fn [primitives/Int] primitives/Int), got primitives/Int`, exit 1 | the same |

- **Both defects stand as §8.7 states them.** The arity sibling is 1075's
  wrong-callee face; the unary leg is T-MSIG with the binary clause first.
- **One green control has the same weakness.**
  `overlap_any_constituent_disjoint_control` requires exit 1 for `(f 0)`.
  It passes on the value today (probed: exit 1 and no diagnostic), and
  would also pass on a refusal.
- **Rule for these cells, in §13:** a process value a cell requires is not
  1, and the cell asserts that no diagnostic is printed.

**Condition 51's two binary bare-call controls are closed as intake.** They
are red on T-MSIG (§8.7) and now carry its line.

**Lead, entered and not graded: cache restore skips a target whose symbol it
cannot find.** `crates/cranelisp-backend/src/cache/mod.rs::load_cached_object`
inserts an address only when the label resolves and returns `Ok` otherwise.
[Backend §6](../../design/backend/backend.md#6-cache-and-linking) makes a
resolution failure a cache-load error, never a skipped slot. Confirmed at
source. No program that reaches the skip is known, so no face is graded and
the register does not count it. **It becomes reachable by a mistake in
§19.4's change-set,** which renames every function symbol restore reads.
Class `null-got-slot` if a face appears. `dev`(backend)'s module tests hold
it (§13).

## 9. Evidence delta for `test`

### 9.1 Delivered and accepted

Ranked by harm. Every cell is solution evidence through the binary, has a
`// spec:` line, and stands beside its control.

| # | Condition | Wrong implementation to reject | Fixture and control | Today |
|---|---|---|---|---|
| 1 | **C-FORWARD-TYPE** (§5.13.1). A written type in a `defn` signature, a `deftype` field, an `impl` target or an `impl`'s trait may name a declaration later in the cluster; two types may name each other | Resolve only `defn` signatures late; accept the order but lose the constructor's payload type; accept in a file and refuse in a `begin` | One cell per row of §8.1's first five, each yielding a value that depends on the late declaration (42 through the constructor), under `--run` and in one REPL `begin`. Control: the same forms with the declaration first. `locus=crates/cranelisp-typecheck/src/program/register.rs::register_cluster`, provisional | red ×10 (`--run` and REPL) |
| 2 | ACT-0985 item 2: `tests/spec_09_macros.rs::macro_expanded_begin_impl_before_deftype_dispatches` requires the dispatch (`41`) | — | The S126 fixture, inverted. Same defect line as row 1 | red |
| 3 | **ACT-0985 item 1** (§5.4.5). Two `impl` forms for one `(trait, type)` pair in one cluster refuse the cluster, naming the pair | Keep the later form; keep the earlier; refuse without naming the pair; refuse a later turn's replacement | `(impl Val Int …)` twice with different results: refused, and neither value is produced. Control: the second form in a later REPL input replaces the first and yields its value. `class=silent-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs`, provisional | red ×2; control green |
| 4 | **ACT-0985 item 3** (§7.2.2). A higher-kinded method whose constructor variable occurs only in its result is refused at the trait declaration | Refuse at the first `impl` or call instead; refuse a method that also takes `(f a)` | `(deftrait (Applic f) (inject [:a x] (f a)))` with no `impl`: refused, located at the declaration. Control: `Functor`'s `fmap` declaration alone compiles. `class=silent-accept locus=crates/cranelisp-typecheck/src/traits`, provisional | red ×2; control green |
| 5 | **C-MOUNT-IMPORT** (§8.4.4). A module path reached through an export mount names the same module for `import`, `export` and qualified reference | Resolve the mount for `import` only; resolve only when the mount's owner is already loaded | `a` holds `(export [(cs str) [other]])`. `main` imports `[a.str [split]]` and calls it: 42, with and without a prior import of `a`. One cell for `(export [a.str [split]])` in a third module. Control: `(a.str/split)`. `class=wrong-reject locus=src/process_form/dependency.rs::handle_import`, provisional | red ×6; control green |
| 6 | 1080, two faces. A mismatch names the site's required type as expected | Correct the return annotation only | Add legs `if_condition` (`(if 1 2 3)`: expected `Bool`, got `Int`) and `value_annotation` (`(let [x :primitives/Float 1] x)`: expected `Float`, got `Int`) to `s124_return_diagnostic_roles`, REPL and `--run`. 1080's defect line | red ×4 |
| 7 | 1097, second face. A user type named like a primitive scalar is itself in a trait method signature | Stop fabricating for unimported names but still capture a declared one | `(deftype Float (MkF [:Int v]))`, `(deftrait Tr (mk [self] Float))`, an `impl` for `Int` returning `(MkF x)`: 42. Controls: the type named `Flt`; the signature written `main/Float`. 1097's defect line | red ×2; controls green |
| 8 | **SM-1 no-wait guard** ([module-load drive §2.4](../../design/int/s127-module-load-drive.md#24-cycles)). A reference to a module's child from a module its parent imports is no cycle | Load the ancestor with a wait | `P` holds `(mod c)` and imports `z`; `z` writes `(P.c/f)`; `main` calls through `P`: 42 under `--run` and at the REPL, and no output names a circular dependency. A safety fence: green today, and it must stay green through SM-1 | green |
| 9 | ACT-0985 item 4 (§3.3.2), reduction | — | First establish whether a trait method signature can constrain a non-`Self` variable; §8.3 records one spelling that is refused before any body. If a legal spelling exists: an impl body that narrows that variable to `Int` is refused as a skolem escape, beside a body that uses only the constraint's interface. If none exists, return that to `qa` with the spellings tried; no cell | returned: none exists (§8.6) |

**§9.1 is accepted** (`qa`, 2026-12-05), from `test`'s focused run of the
51 allocated cells: 24 passed, 27 failed.

- **Each red fails on its clause:** ``unknown type `Token` ``, ``unknown
  type `B` `` and `unknown trait: Val` (rows 1 and 2); the duplicate pair
  yields `42` where a refusal naming the pair is required (row 3); the
  declaration compiles where a refusal is required (row 4); `module 'a.str'
  not found`, imported and re-exported (row 5); `expected primitives/Int,
  got primitives/Bool` and `got primitives/Float` (row 6); `expected
  primitives/Float, got main/Float` (row 7). None fails in setup.
- **Row 8 is green** in both modes, as a fence should be before SM-1.
- **Token repairs delivered:** nine 1071 cells and three 1104 cells.
- **Limit:** the cells run under `--run` and at the REPL. `--link` is
  evidenced for none of rows 1 to 7.


**C-INDEX-DEPTH is delivered and accepted** (`qa`, 2026-12-07): a file the
session never references cannot end it (§8.6). Acceptance evidence, with a
safety-fence control.

- `tests/search.rs::s127_unreferenced_depth_64_not_end_repl` and
  `s127_unreferenced_depth_512_not_end_repl` are red;
  `s127_unreferenced_depth_4_indexed_control` is green.
- **Each red fails on its clause.** `qa` replayed the three fixtures on the
  debug binary: at 64 and 512 levels the output holds `error: stack
  exhausted` and the exit is 139; at 4 levels the session exits 0 and
  `/search` offers `(import [deep [depth-marker]])`. At 512 the value `3` is
  sometimes not printed before the signal; the assertion fails either way.
- **Limit:** accepted from that replay and `test`'s reported run; `qa` did
  not run the cells in this dispatch. A 512-level quoted
  file is over the nesting limit (condition 53), so its leg meets a located
  refusal once the limit is built; the cell requires only that the session
  survives.

### 9.2 Delivered and accepted, with returns

`test` delivered the cells of §11 and §12 in four new binaries
(`tests/s127_nesting_limit.rs`, `tests/s127_module_rules.rs`,
`tests/s127_overlap_registration.rs`, `tests/s127_impl_fixed.rs`) and in
the binaries §11.1 names: 117 new tests, 27 green and 90 red, with 30
contrary tests rewritten and no test-target warning.

**§9.2 is accepted** (`qa`, 2026-12-07), from `test`'s focused runs and its
clause map, read against the cell sources. `qa` ran no cell.

- **Each red fails on a clause of its condition**, except as returned
  below: the value 42, 23 or 0 where a refusal is required (conditions 48,
  49, 51 and 52); no diagnostic naming `p.cl` (condition 52); `stack
  exhausted` (condition 53); `expected primitives/Int, got primitives/Bool`
  (condition 54).
- **Every wrong implementation of conditions 48, 49, 51, 52 and 54 has a
  cell that rejects it**, by the clause map. Condition 53's fourth is
  rejected for four shapes of five (returns, below).
- **Defect lines are as §12 gives them:** 19 in `tests/s127_module_rules.rs`,
  and on the helper-last cells and the rewritten `def_over_export` cells.
- **Condition 55** is red at the declaration in all ten cells, as §11.4
  accepts.
- **Condition 49's qualified leg of the parent's own export is green,** so
  `private_submodule_parent_export_control` holds on both routes.
- **The fixture survey of §11.1 covered three files.** §11.4 counts the
  rest.

**Returns to `test`**, each allocated in §9.3:

1. **REPL refusal legs accept an error from any turn.** The REPL legs of
   conditions 48 and 51 and of §11.1's rewrites assert an error somewhere
   in the session. Where a later turn uses the spelling, that assertion
   passes today on the later turn's ambiguity or codegen error, as in
   `overlap_unused_pair_refused_repl`. Those cells are red on their
   survival clause, so they stand, but the refusal clause does not observe
   the refused turn.
2. **The annotation shape is the vector shape** (§8.7).
3. **Two controls of condition 51 are red on a defect** (T-MSIG, §8.7) and
   carry no defect line.
4. **Eight within-limit cells are red on 1067** (§8.7) and carry no defect
   line.
5. **The parent-failure REPL legs do not require that the turn yields no
   value.**
6. **Six `// spec:` lines of `tests/s127_nesting_limit.rs` name two files
   on one line,** and `spec_link_check.py` reads the second file's section
   against the first file.

**Withdrawn:** condition 53's nested-pattern shape.
[Spec §6.6.1](../../spec/06-pattern-matching.md) forbids nested patterns,
so no legal fixture exists, and a refusal there is not a depth refusal.

### 9.3 Delivered and accepted, with returns

Ranked by harm. Every cell is solution evidence through the binary, has a
`// spec:` line, runs with no standard library, and stands beside the
control named. Name stems take the `s127_` prefix; `test` chooses the file.
A cell is acceptance evidence unless marked a fence.

| Rank | Package | Cells | Expected today |
|---|---|---|---|
| 1 | 1075's wrong-callee face (§8.7; spec §8.6.5) | `polymorphic_import_beside_local_selects_import`, *three modes*: §8.7's subject requires 2. One cell `polymorphic_import_beside_local_controls`: the local renamed, the qualified call and the monomorphic import each yield 2. `polymorphic_import_beside_local_by_arity`, `--run`: §8.7's last row requires 1 | red: a value other than 2 under `--run` and `--link`, a codegen error at the REPL; controls green; the arity cell red on `Verifier errors` |
| 2 | Condition 53, refreshed (§12) | The annotation fixture; the macro-result cells; the message assertions; 1067's line on the within-limit cells that stay red | §12 |
| 3 | Condition 52, added (§12) | The removed declaration; the REPL legs' value clause | red |
| 4 | Condition 49, one fence, and condition 50's inside faces (§12, §6) | `ancestor_is_no_dependency_edge`; `dotted_reexport_inside_qualified_pattern`, `dotted_reexport_inside_qualified_trait_method` | green; red, red |
| 5 | T-MSIG (§8.7) | The line `class=wrong-reject locus=crates/cranelisp-typecheck/src/candidate_selection.rs::candidate_is_compatible found=S127 owner=/dev` on `overlap_any_constituent_disjoint_control_int_pair` and `_bool_pair`. One cell `multi_signature_candidates_select_by_any_clause`: both families with the binary clause first, `(f 0)` requires 1 and `(f 0 0)` requires 2 | the two existing cells red; the new cell red on its unary leg |
| 6 | Return 1 | Each REPL refusal leg asserts the error in the output of the turn that is refused, as `observed_turn` does in `tests/repl_introspection.rs` | still red, now on the refusal clause |
| 7 | The generated `defmacro` diagnostic (§8.7; spec §9) | `generated_defmacro_clause_error_names_the_call`: §8.7's subject requires the call's line and `in expansion of`. Controls: §8.7's other two rows. Line `class=unanchored-expansion-diagnostic locus=src/process_form/macro_clause.rs found=S127 owner=/dev`, with the class's row added to the defect-class vocabulary | red; controls green |
| 8 | The fixture survey, completed (§11.4) | Read the 43 functions the scan lists outside the three files already read. Add the parent and its declaration where the test reaches the child as a dotted module. Report each function left alone with its reason | no cell changes colour today |

**Held, not in this dispatch:**

- **Condition 52's lock after a REPL `import` or qualified reference** whose
  parent fails, and **its lock after a save** whose rebuild loads a failing
  parent: S127-Q3, with the user.
- **Any assertion on the content of an overlap refusal:** S127-Q4, with the
  user. Condition 51's cells assert the refusal only.

**Completion criteria for `test`:**

- Each cell above exists under its stem, or is returned with the spellings
  tried when no legal fixture exists.
- A focused run of the touched binaries is reported by name: each red with
  the diagnostic it failed on, each control green, no test-target warning.
  A red that fails in setup, or on another clause than stated, is reported
  as such.
- A red for a defect carries the line given. A red for a ruling that is not
  built carries none.
- The clause map is extended for the new and changed cells.
- `python3 tests/plan/spec_link_check.py` reports no anchor in a touched
  file (return 6).
- No cell of §9.2 is deleted or ignored. The nested-pattern shape has no
  cell.

**§9.3 is accepted, with three cells returned** (`qa`, 2026-12-07). `qa` ran
the ten binaries `test` names with `tests/s127_impl_fixed.rs` and
`tests/search.rs`: 1,122 cells, 949 passed, 173 failed, no test-target
warning. The ten binaries match `test`'s report cell for cell (1,054 cells,
161 failed).

- **Each new red fails on its clause:** a process value other than 2 under
  `--run` and `--link`, and `undefined function: f` at the REPL (rank 1);
  `stack exhausted` (rank 2); `(p.c/f)` yields 42 after the declaration is
  removed, and no lock names `q.cl` (rank 3); `unknown constructor in
  pattern: x/T.MkT` and `undefined variable: x/Tr.tm` (rank 4); `a.cl:5:1`
  with a synthetic span where line 3 is required (rank 7). None fails in
  setup.
- **Controls and fences are green:** the three 1075 controls in three
  modes, the kept-declaration control, both legs of
  `ancestor_is_no_dependency_edge`, condition 50's own-parent and bare
  controls, and the two diagnostic controls.
- **Return 1 is closed.** Each REPL refusal leg reads the one turn between
  two evaluated sentinels. The reader was shown to detect on the product's
  own output: a REPL error is printed on standard output, inside the
  bracket. `s127_refused_turn_observer_controls` holds both legs of its
  detection.
- **Returns 2 to 6 are closed.** The annotation cell nests in the
  annotation alone and is green at 100; T-MSIG's line is on its two cells
  and 1067's on eight; the parent-failure REPL legs forbid the value; no
  `// spec:` line names two files.
- **The fixture survey is complete:** 43 functions, one changed
  (`tests/cli_missing_entry.rs::w4_mapped_entry`), each other with its
  reason.
- **The nested-pattern shape stays withdrawn** (§9.2). `test`'s return was
  right: spec §6.6.1 forbids the fixture.
- **Returned (§13):** `s127_polymorphic_import_beside_local_by_arity` and
  the unary leg of `s127_multi_signature_candidates_select_by_any_clause`
  pass on a refused compile's exit status, and
  `overlap_any_constituent_disjoint_control` would (§8.8).
- **Limits.** Condition 53's limit and location assertions are reached by
  no run: every red there is the same stack exhaustion (§12). The second
  assertion of the generated-`defmacro` cell, `in expansion of`, is not
  reached either. Condition 55 is red at the declaration (§11.4).
- **The vocabulary row** for `unanchored-expansion-diagnostic` was `qa`'s
  to add, and is added: `tests/AGENTS.md` assigns vocabulary edits to `qa`.
  `test` was right to leave it.

Not allocated to `test`:

- **Module-load drive §1.2's wording table and §2.2's census** are
  `review`'s grep and `dev`'s module tests; no solution condition differs
  from §9.1 rows 5 and 8 and condition 52.
- **Row HF-1** ([platform §4.6](../../design/platform/platform.md#46-release-through-the-host)).
  The five 1018 cells are the acceptance evidence and exist, red. The seam
  tests are `dev`(platform)'s. No new solution cell: a wrong
  implementation that frees twice or never frees fails those five cells'
  host-ledger balance. `qa` closes 1018 by re-reading the ledger on the
  corrected build with `CRANELISP_ALLOC_PARITY`, and states the residual
  as a number. The ABI change from 11 to 12 is covered by the existing
  refusal of a platform built against another ABI.
- **Row SH-1's codegen-failure path** (§8.6): `dev`(`src/`)'s module test.
- **Module tests that build the superseded coexistence at their own seam**
  are `dev`'s, in the change-set that builds the refusal (§11.1).
- **The nesting gate over every node kind** is `dev`(frontend)'s module
  test (§12, condition 53).
- **Retirement's selection, the derived ancestors and the second
  re-anchoring site** are `dev`(`src/`)'s module tests (§12, conditions 52
  and 49; §8.7).
- **ACT-0985 decision 4** is not ruled; no cell.

## 10. Handoffs

| To | Item |
|---|---|
| `sprint` | §17: wave 1 is adequate, 18 cells green, no regression; the public-API check is red until the checkpoint; a new typecheck defect, grade C, a private product type's accessor reachable from outside. §16: the wave 0 baseline is 292 failures of 9,223, as predicted, none unexplained. §8.5: 32 defects on 177 cells, and 117 reds for rulings that are not built; the focus band is 18 defects on 115 cells. §8.8: 1075 is two defects, typecheck's at grade B and the backend's direct-call tail at grade A; a host import by bare name is a backend defect, grade A. §9.3 and §13 are accepted. §15 is the third dispatch for `test`: the cells S127-Q3 and S127-Q4 released, five rewrites and five re-points. §11.5 is the suite census: it must reach `docs` and `dev`(`src/`) before the refusal is built. The document checker's one finding outside this document goes to `dev`(`stdlib/`), last row |
| `test` | Delivered and accepted: every dispatch of S127 (§19.64). Nothing owed in phase 5 |
| `spec` | **Release of a deep value** (§8.7): the specification does not say whether releasing a long linked value must run in bounded stack. Disposed since §15 was written: the `begin` example of §5.13.2, the fallback-load failure of REPL §14.5 and bare `/mod` of REPL §3.9 |
| `arch` | **The parent-split fallback** (§17.1) is a guarded impossibility in one home table and the specified outcome across a re-export. The stated reason is wrong: `deftype-` registers the accessor public. The guard should be measured, by `dev`(typecheck)'s visibility test. Row AC-1's two falsifiers each have a cell, delivered: the cached acceptance, and the acyclic program refused as circular (condition 49). **`/search` and undeclared children:** 14 fixtures of `tests/search.rs` index a nested file with no declaring parent, and neither row AC-1 nor row SM-1 says whether the index offers an import the drive will refuse. **Keyed consumption §1.3's defect** is reproduced, with two further faces: the reverse order, and a label spelled like a wrapper (§8.8) |
| `design`(int) | [Load drive §6.1](../../design/int/s127-module-load-drive.md#61-the-two-walks-that-count-before-the-gate)'s first build site was not reproduced: a malformed form before a generated `defmacro` is re-anchored today (§8.7). Its second is a defect with a cell. §2.5's falsifier and its dependent lead are cells; the unparseable-save lead is `dev`'s module test (§12, condition 52). **The `begin` cell of load drive §7** is not a legal input: §5.13.2 refuses a module-phase declaration inside a `begin`, and §2.3's "an `import` installed by a form an earlier settle passed" names that case. §15.5 uses a macro checkpoint |
| `design`(typecheck) | T-MSIG (§8.7): the trial reads one scheme where [use-site selection §5.2](../../design/typecheck/use-site-candidate-selection.md#52-application-constraints-including-auto-curry) gives a family its clauses. 1075's two seams are observed as [monomorphisation §3.1](../../design/typecheck/monomorphisation.md#31-components) reads them (§8.8). No precedence cell exists or is owed (§12, condition 51) |
| `design`(backend) | [Compile-to-module §19.5](../../design/backend/compile-to-module.md#195-evidence) proposes the `discover-tests` repro in `--run` and `--link`; the primitive is refused outside the REPL, so those legs cannot be built (§13.2). Of the faces §19.1 leaves unprobed: the reverse order is reachable and refuses a legal program, and so is a label spelled like a wrapper; no primitive but `discover-tests` binds inside the unit; the platform arm and the lambda spelling are not probed (§8.8). Cache restore's skip contradicts backend §6 (§8.8) |
| `dev`(backend) | §19.5's unit cells, with the two cache-restore tests of §13.5 and the per-arm import cells of §13.2. The cache-restore negative is not in §19.5 |
| `dev`(`src/`) | Row SH-1's codegen-failure module test with the staging-owner rows (§8.6). Module tests for retirement's selection, the derived ancestors read by selection and the cache closure only, and the re-anchoring of both build sites (§12; §8.7). **Before the overlap refusal is built:** the six module tests §11.5 names build a refused pair and are kept or re-fixtured in that change-set. The module rows of load drive §7 (§15.4). The overlap diagnostic carries the word `overlap` (§15.6). A module-phase declaration inside a `begin` is a defect with a cell (§15.5) |
| `dev`(frontend) | A module test of the nesting gate for every node kind the tree builder recurses through (§12, condition 53). The helper constant in `tests/helpers/e2e.rs` is replaced by the crate's when it lands |
| `dev`(typecheck) | The private accessor defect and its visibility test (§17.1). 1103's change-set replaces `trait_qualified_primitive_operator_collapses_to_builtin`; tell `qa` the new name for spec §7.4.2a. The module tests of §11.1 |
| `qa`, owed | Each wave's run compared with §16's failing names. The unreached assertions of §15.11 re-read when their behaviour is built. ACT-0985's cell after its ruling. Re-cite §7.4.2a with 1103 |
| `docs` | **Before the overlap refusal is built:** [the traits guide](../../user/guide/traits.md) declares its own `Eq` with `=` and `!=` in a module that has the prelude's. Spec §8.6.4 refuses that module, and `tests/user_samples.rs::samples_traits` turns red with it (§11.5) |
| `dev`(`stdlib/`) | The stdlib plan links the deleted action ACT-0961 at its line 132 (document checker) |

## 11. Reassessment under the rulings

**The rulings make 30 solution tests contrary, leave their neighbours
standing, and add no contrary test for S127-Q2.** Read from source on
2026-12-07, with probes of the `66561a42` debug binary for today's
outcome. No suite run. `test` has rewritten the 30 (§9.2).

### 11.1 Contrary tests

Each asserts an outcome the spec now forbids. `test` rewrites each to the
outcome stated; the condition it then serves is in §12.

| Rule | Tests | Asserts today | Becomes |
|---|---|---|---|
| §8.6.4, accessor and trait method | `tests/spec_05_definitions.rs::impl_method_named_like_field_accessor_registers_beside_accessor`, `impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg` | `Box.v` and `HasV.v` both register; the bare call is ambiguous and both qualified calls yield values | The input that completes the pair is refused; `(Box.v (Box 5))` still yields 5; nothing is published for `HasV`. Condition 51, origin leg. The control `impl_method_with_distinct_name_registers_beside_accessor` stands |
| §8.6.4, import and local | `tests/spec_08_name_shadowing.rs::def_over_import_repl_rejected`, `def_over_import_run_rejected`, `def_over_import_link_rejected`, `import_over_def_run_rejected`, `def_over_glob_import_run_rejected`, `mode_parity_def_over_import_same_rejection_all_modes`, `import_over_def_repl_separate_turn_rejected`; `tests/spec_08_modules.rs::import_used_then_shadowed_by_defn_is_rejected_error`, `import_shadowed_by_defn_before_first_call_is_rejected_error` | `util/measure` and a local `measure`, whose schemes unify, both register; a later bare use is ambiguous and lists both | The later declaration is refused although nothing uses the spelling. At the REPL the earlier one still answers: `(measure [1 2 3])` yields 3 after the refused `defn`. Condition 51, cell 1 and the three-mode leg |
| §8.6.4 and §8.8.3, prelude and local | `tests/spec_08_name_shadowing.rs::def_over_prelude_repl_rejected`, `def_over_prelude_run_rejected`, `def_over_prelude_link_rejected`, `private_defn_over_prelude_provided_name_rejected_neg` | A local `gulp` beside the prelude's registers; the use is ambiguous | The local declaration is refused, used or not, public or private. Condition 51, origin leg |
| §8.6.4, trait method and function | `tests/spec_08_name_shadowing.rs::deftrait_method_name_over_prelude_provided_name_rejected_neg`, `deftrait_method_name_over_explicit_import_rejected_neg` | A trait method `gulp` of type `self -> Int` beside a function `Int -> Int` compiles, exit 0 | Refused: with the bound disregarded the two unify. Condition 51, constraint leg |
| §8.6.4, definition and export (condition 48) | `tests/spec_08_name_shadowing.rs::def_over_export_repl_rejected`, `def_over_export_run_rejected` | A definition beside an export of another declaration registers; the use is ambiguous | Refused at registration. They become condition 48's public-definition and separate-input cells |
| §8.6.4, condition 47's fixture | `tests/qualified_self_reference_mc_x3.rs::s126_own_home_qualified_repl_selects_local`, `s126_own_home_qualified_run_selects_staged_local`, `s126_own_home_neg_bare_call_stays_ambiguous`, `s126_own_home_other_module_control`, `s126_own_home_imported_definition_control`, `s126_import_only_local_definition_control` | `m/f` and a local `f`, both `Int -> Int`, coexist | Condition 47 stands on a fixture the rule admits: `m/f` takes `Bool`, the local `f` takes `Int`. `(user/f 2)` yields the local value; `(user/f true)` is a type error and never `m/f`'s value, so a qualifier read as the bare name stays red; an unconstrained `(let [g f] 0)` is ambiguous and lists both |
| §8.6.4, REPL §4.1.11 | `tests/repl_introspection.rs::identically_typed_candidates_both_list_neg_no_ambiguity_at_lookup`, `identically_typed_candidates_ambiguous_use_still_rejected_neg_no_silent_selection`, `info_lists_identically_typed_candidates`, `doc_lists_identically_typed_candidates` | `a/f` and `b/f`, both `Int -> Int`, are imported and listed | The second import is refused; lookup, `/sig`, `/info` and `/doc` then report `a/f` alone. The requirement they cite goes to `spec` (§10) |
| §8.1.1, undeclared child | `tests/spec_08_modules.rs::fq_ref_autoloads_absolute_module_path` | `util/helper.cl` with no `util.cl` loads on reference | Refused. Its subject, an absolute path with no preceding import, keeps a cell with `util.cl` declaring `(mod helper)`. Condition 52 |

- **Overlapping fixtures incidental to another subject.**
  `tests/spec_08_modules.rs::dotted_member_under_ambiguous_trait_parent_is_rejected_neg`
  and `impl_ambiguous_trait_names_both_candidates_neg` give two traits `T`
  one method `m` of type `self -> self`. Under the rule the import is
  refused before the dotted member is read, and a refusal naming both
  declarations would still satisfy the assertion. `test` gives the two
  methods disjoint result types.
- **Fixtures of the §8.1.1 kind.** `test` read the nested-file fixtures of
  `tests/spec_08_modules.rs`, `tests/spec_09_macros.rs` and
  `tests/repl_watch.rs`. It declared the children of the two null-import
  fixtures and left the rest: parents written by shared helpers, library
  search roots, and children no test reaches as a dotted module. §11.4
  counts the other files.
- **Module tests are `dev`'s.**
  `crates/cranelisp-typecheck/src/adt/tests.rs::contested_accessor_and_trait_method_selects_trait_and_records_dispatch`,
  `crates/cranelisp-typecheck/src/program/body/tests.rs::own_module_qualified_call_selects_local_over_import`
  and their neighbours build the coexistence at their own seam. `dev`
  keeps or re-fixtures each in the change-set that builds the refusal and
  tells `qa` the names.
- **`crates/cranelisp-frontend/src/ast_builder/tests.rs::trait_head_grammar_parity_deftrait_and_impl_agree`**
  holds no bracketed head, so it proves nothing about S127-Q2. `dev`
  (frontend) extends it with the implementation.

### 11.2 Tests that stand

Not contrary, and not edited:

- **Disjoint types:** accessors of two nominal types (`Box.v`, `Cup.v`) in
  `tests/spec_05_definitions.rs` and `tests/spec_field_accessor.rs`;
  `distinct_terminal_overlap_collides`; the `Int` and `Bool` candidates of
  `two_imported_candidates_both_list_at_bare_lookup_and_sig` and
  `prelude_and_local_candidates_both_list_at_bare_lookup_and_sig`.
- **One terminal:** `glob_and_reexport_of_same_terminal_dedup`,
  `reuse_by_reexport_same_terminal_dedups`, `one_terminal_reached_two_ways_lists_once`.
- **Not value declarations:** the trait, type and macro cells of
  `tests/spec_08_name_shadowing.rs` sections 7 and 8, other than the two
  trait-method cells above.
- **No pair:** `suppressed_prelude_allows_local_def_of_prelude_name`,
  `no_prelude_allows_local_def_of_would_be_prelude_name`,
  `fq_reference_reaches_shadowed_prelude_name`.
- **Tolerant:** six cells of `tests/spec_08_prelude_outer_scope.rs` and
  two elsewhere require a failure and no silent winner. They pass under a
  registration refusal and do not tell it from a use-site ambiguity.
  They stay as fences against a silent winner; condition 51 carries the
  rule. §11.5 names them; this bullet first counted four, by inspection.
- **Not re-read:** the `s124_1075_*` fixtures, which `spec` read as
  disjoint by arity.
- **S127-Q2:** the seven refusals `spec` lists keep their literal
  unbracketed fixtures, which stay invalid.

### 11.3 Annotations

`spec` cleared 88 annotations. `qa` restored 42 as `[S127 — partial: …]` or
`[S127 — nonconforming: …]`: the former covers still evidence the text the
rulings left alone, and the note names what is uncovered and where its
cells are allocated.

- **Restored:** the S127-Q2 sections of
  [grammar §2.2.3](../../spec/02-grammar.md), [types §3.3 to §3.9.2](../../spec/03-types.md),
  [definitions §5.3 to §5.4.5](../../spec/05-definitions.md),
  [traits §7.1 to §7.12](../../spec/07-traits.md) and
  [REPL §1.4](../../repl/spec/01-display-format.md); the registration
  prerequisite in types §3.5.3, definitions §5.2.6,
  [patterns §6.2.1](../../spec/06-pattern-matching.md) and
  [modules §8.3.10, §8.3.11, §8.6.1, §8.6.2, §8.6.4, §8.6.5, §8.8.1 and §8.8.3](../../spec/08-modules.md);
  modules §8.2.3 and §8.7.3; types §3.5.2 and definitions §5.13.1;
  [REPL §14.5](../../repl/spec/14-file-watching.md).
- **The 46 left cleared then are restored** (2026-12-07, after §9.3's
  acceptance). None reads `Uncovered S127`, and
  `spec_coverage_reconcile.py` reports no cleared row awaiting `qa`.
  - **Nonconforming, with the failing cells named, 17:** the registration
    refusal in patterns §6.2.1, definitions §5.2.6, traits §7.3.1, §7.4.2a,
    §7.11 and §7.11.2 and modules §8.6.2, §8.6.4 and §8.6.5; the parent
    declaration in modules §8.1.1; the nesting limit in appendix C §C.7; the
    `/mod` route of REPL §14.5.
  - **Tested or partial, 9:** accessors of two types (definitions §5.2.6);
    disjoint candidates (modules §8.3.5, §8.3.9 and §8.6.4); the private
    submodule and import-locality paragraphs of modules §8.7.3; modules
    §8.5.4, traits §7.4.2a and the re-`impl` paragraph of REPL §18.7, each
    with its nonconforming or unevidenced part named.
  - **Impl-fixed text, cells red at the declaration, 10:** types §3.3.2,
    §3.4.1, §3.5.1 and §3.9.3, traits §7.1, §7.1.4, §7.3.6, §7.4.1 and
    §7.12.1 and the heading of REPL §18.7 (condition 55).
  - **Kept uncovered as before S127, 5:** trait re-declaration (definitions
    §5.3.4, traits §7.1.6, REPL §18.6), same-spelled macro candidates
    (macros §9.3.6) and the overload-search bound (types §3.10).
  - **Partial, from §13.4's cells, 4:** the renamed rows of modules §8.3.5
    and §8.4.5. **Uncovered, no cell, 1:** the multi-entry
    composition row of modules §8.3.11.
- **Traits §7.4.2a keeps four of its six former cells.** One now asserts the
  registration refusal; the other is the module test defect 1103 removes
  (§8.4).
- **REPL §4.1.11, restored after `spec`'s any-overlap revision**
  ([self-documentation](../../repl/spec/04-self-documentation.md)): its
  heading and three rows are `[S127 — partial: …]`. The standing cells list
  disjoint candidates, which the revised text still requires. That a
  refused candidate is not listed is evidenced by the four rewritten cells,
  red until §8.6.4's refusal is built.
- **Contrary names removed from restored bands:** `def_over_import_repl_rejected`
  from §8.6.4 and
  `impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg` from
  §8.6.5, each named in its note as asserting the superseded outcome.

### 11.4 Limits and residuals

- **The contrary list was by inspection and was a lower bound.** The
  suite census has now measured it: five further contrary tests, one
  user-guide sample and six module tests (§11.5).
- **A restored annotation asserts that its tests' fixtures stay legal**
  under §8.6.4 and §8.1.1. For §8.6.4 the census is the measurement:
  no test outside §11.5's rows holds a refused pair. For §8.1.1 the
  bound below still stands, refuted by the implementing wave's run.
- **The §8.1.1 fixture count is an upper bound of 72 test functions in 15
  files**, by [`nested_fixture_scan.py`](s127-census/nested_fixture_scan.py):
  a text scan for a nested `.cl` fixture with no parent file, or no `mod`
  of it, in the same function. `test` read the 29 in three files (§11.1).
  43 in twelve files are unread, 14 of them in `tests/search.rs`; §9.3
  allocates them. Five are condition 52's own negatives. Refuted as a bound
  by a test that turns red for an undeclared child and is not listed.
- **§8.1.1 costs the corpus nothing.** Every one of the 52 dotted modules
  of `stdlib/` and the three of `examples/` has its parent's source and a
  `mod` declaration in it; `exemplar/` holds none (measured from source,
  2026-12-07).
- **Condition 55's reds cannot be accepted clause by clause** while the
  declaration is a parse error (§12). Residual, by the user's ruling that
  implementation is carried.

### 11.5 The suite census

**Measured on 2026-12-07: 66 tests reach a module scope that spec §8.6.4
refuses. 46 are red today and every one is a cell of condition 48 or 51 or a
rewrite of §11.1. 20 are green today: five are contrary and were missed by
inspection, one is a user-guide sample, six are `dev`'s module tests, and
eight pass under the refusal as they pass now.** §15.7 allocates the
consequences.

| Tests holding a pair the rule refuses | Count | Disposition |
|---|---|---|
| Red today: condition 51's cells | 20 | as allocated (§12) |
| Red today: §11.1's rewrites, with condition 48's three cells | 26 | as allocated (§9.2, §12) |
| Green today, contrary: `tests/repl_introspection.rs::s126_own_home_sig_selects_only_local`, `s126_own_home_clif_selects_only_local`, `s126_own_home_clif_refusal_local_line_pastes`, `s126_own_home_clif_refusal_imported_line_pastes`, `s126_own_home_disasm_selects_only_local` | 5 | `m/f` and a local `f`, both `Int -> Int`; the local definition is refused, so each turns red. `test` gives them condition 47's rewritten fixture (§15.7) |
| Green today, a user-guide sample: `tests/user_samples.rs::samples_traits` | 1 | [the traits guide](../../user/guide/traits.md) declares its own `Eq` with methods `=` and `!=` beside the prelude's. With bounds disregarded each pair unifies, so the sample's module is refused. To `docs` (§10) |
| Green today, `dev`(`src/`)'s module tests: `src/code_facts/tests.rs::an_imported_bare_name_selects_the_body_it_names`, `same_typed_definitions_are_refused_and_listed_by_module`; `src/repl/commands.rs::candidate_query_answers_none_one_and_several`; `src/repl/mod.rs::lookup_prelude_fallback_leaves_two_public_candidates_unresolved`, `lookup_prelude_fallback_selects_public_from_private_public_pair`; `src/session_v4/persistence_tests.rs::session_lock_holds_until_every_failed_module_reloads` | 6 | each builds the pair at its own seam. `dev` keeps or re-fixtures each with the refusal (§10) |
| Green today, tolerant: `tests/spec_08_prelude_outer_scope.rs::explicit_glob_import_over_prelude_distinct_terminal_poisons`, `explicit_specific_import_over_prelude_distinct_terminal_poisons`, `explicit_import_over_prelude_neg_emits_ambiguity`, `super_import_wrapper_collides_when_prelude_globs_primitive_neg`, `two_explicit_globs_same_name_is_ambiguous`, `two_explicit_specific_imports_same_name_is_error`; `tests/nullary_return_dispatch_method_only_import.rs::method_import_same_name_two_modules_conflict_neg`; `tests/spec_05_definitions.rs::accessor_neg_synth_does_not_shadow_existing_binding` | 8 | each requires a failure, read from source. Two require the word `ambiguous`; their fixtures use the spelling bare in the refused compile, and [typecheck §5.3](../../design/typecheck/typecheck.md#53-overlap-at-registration-row-ov-1) reports that use as the ambiguity. They stay as fences against a silent winner and do not tell a registration refusal from a use-site one |

- **90 further tests hold a same-spelling pair the rule keeps**: disjoint
  types, or disjoint constituents. They stand.
- **No pair was unassessed.**
- **Method.** The corpus instrument with one addition
  ([`suite-instrument.patch`](s127-census/suite-instrument.patch)): every
  compiler session writes its exposures and schemes each time it settles,
  shuts down or is dropped, once per distinct state, tagged with the test
  nextest was running. It no longer exits early. The patched build ran the
  whole suite in a scratch copy of the working tree with its own target
  directory. [`suite_census.py`](s127-census/suite_census.py) forms each
  module's candidate sets as §7.2 does and applies §7.5's comparison; the
  rows are in [`suite-census-pairs.tsv`](s127-census/suite-census-pairs.tsv).
  10,790 states were written by 4,661 of the run's 9,174 tests.
- **Detection, both legs, on this path.** The instrument lists all 20 of
  condition 51's cells that are red for an admitted overlap. It lists none
  of that condition's renamed, disjoint and one-terminal controls as
  refused, and it reports the three T-MSIG cells' disjoint pair as kept.
- **Limits.**
  - A test is seen only if it drives the binary or builds a compiler
    session. 4,513 tests wrote no state; the crates' own unit tests are
    among them, so §11.1's typecheck module tests stay `dev`'s to find.
  - A pair is seen only if today's compiler registers both declarations
    and the session then settles or ends. A REPL state between two settles
    is not seen.
  - The scratch run is not the suite baseline. It had 342 failures. The
    scratch copy has no Git metadata and no role package, and 36 failure
    lines report a platform library that was not found; those tests'
    fixtures may not have registered. The register's count (§8.5) stays
    unobserved.
  - Schemes are compared as printed (§7.5).
  - Table entries that key an instantiation, whose spelling opens with a
    bracket, are not declarations and are excluded.

## 12. Conditions after the rulings

Each condition states its evidence class, the wrong implementations its
cells reject, and its cells. "Today" is `qa`'s probe of the `66561a42`
debug binary. A cell is acceptance evidence unless marked a fence. Name
stems are `s127_` plus the stem given; `test` chooses the file. `test`'s
run of the delivered cells (§9.2) observed each entry marked "expected". A
cell marked "§9.3" was delivered and accepted there.

**Modes.** A refusal at registration or load is asserted under `--run` and
at the REPL. One cell per condition, marked *three modes*, adds `--link`.
A REPL leg asserts the turn that is refused and that the session then
answers a following turn.

**Diagnostics.** A refusal cell asserts that an error is reported and the
program's value is not produced. It asserts wording only where the spec
states it. The paired control, which differs in one declaration, is what
excludes a refusal for another reason.

### 48. C-DEF-EXPORT, restated

**48.** A module that defines `f` and exports a different declaration under
`f` is refused when it is compiled, whatever the two types, the
definition's visibility, the order of the two forms, and whether anything
references the module.

- **Risk and harm:** a module's public `f` and its own `f` are different
  functions, and which one a caller gets depends on the route.
- **Wrong implementations:**
  1. refuse only through the overlap comparison of condition 51, so a
     pair of disjoint types is accepted;
  2. refuse only when another module references the exporter;
  3. refuse one textual order, or one order of REPL inputs;
  4. refuse a private definition and accept a public one.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `s126_definition_export_private_conflict_run_refused`, `_repl_refused` (exist) | `x` holds `(defn- f [] 11)` and `(export [m [f]])`; `m/f` is `[] -> Int` | refused | red |
| `definition_export_disjoint_refused`, *three modes* | As above with `(defn- f [:Int n] n)`: the two types do not unify | refused. Rejects 1 | red (23) |
| `definition_import_disjoint_control` | The same module with `import` in place of `export` | both are candidates: `(f)` is 23 and `(f 19)` is 19 | green (42) |
| `definition_export_entry_module_refused` (from `def_over_export_run_rejected`) | The entry module holds a public definition and the export; nothing uses the spelling | refused. Rejects 2 and 4 | red |
| `definition_export_separate_inputs_refused` (from `def_over_export_repl_rejected`) | REPL, both orders: the export then the `defn`; the `defn` then the export | the second input is refused and the first still answers. Rejects 3 | red |
| `s126_definition_export_without_definition_*_control` (exist) | No definition | 23 | green |

- **Not allocated:** an export whose terminal is the module's own
  definition. It needs a cycle to construct through files; the predicate's
  terminal comparison is `dev`(`src/`)'s module test
  ([module-load drive §3.1](../../design/int/s127-module-load-drive.md#31-placement)).
- **Defect line for the reds:** `class=silent-accept
  locus=src/imports.rs::install_exports found=S126 owner=/dev`.

### 49. C-PRIVATE-SUBTREE, cells added

Condition 49 stands as §6 states it. The rulings add these clauses
([spec §8.7.3, §8.2.3](../../spec/08-modules.md#873-private-name-semantics)):
an import is local to the importing module, so a child reaches nothing
through its parent merely because the parent imported it; a glob carries
only public names; a private submodule is closed to import, export and
qualified reference from outside the subtree on every route, loaded or
not; a parent closes a child's exports with `mod-`.

- **Wrong implementations added:**
  5. give a subtree accessor every exposure of the ancestor, its imports
     included;
  6. gate the private submodule only when its parent is already loaded;
  7. gate `import` and leave `export` open;
  8. bring an ancestor's private names into a child by glob;
  9. read only the immediate parent's declaration, so a public child of a
     private submodule is open;
  10. keep a cached acceptance after an ancestor's `mod` becomes `mod-`;
  11. make an ancestor that decides access a dependency, so a program whose
      parent imports one child that calls another is refused as circular.

[Row AC-1](../../design/arch/interfaces.md#the-access-rule-row-ac-1) is the
one rule that decides these. Its changes for a user are each a cell here
or in §6: accepted where refused today, D1, the re-export's qualified face
and condition 50; refused where accepted today, the rows below.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `private_subtree_bare_name_needs_import` (fence) | `p` holds `(mod c)` and `(defn- hid [] 42)`; `p.c` uses bare `hid` with no import, and again after `(import [p [*]])` | undefined in both. Control: `(import [p [hid]])` yields 42. Rejects 8 | green |
| `ancestor_import_not_importable_from_child_neg` | `p` holds `(mod c)` and `(import [z [g]])`; `p.c` holds `(import [p [g]])` | refused. Rejects 5 | red (42) |
| `ancestor_import_not_exportable_from_child_neg` | `p.c` holds `(export [p [g]])`; `main` imports `[p.c [g]]` | refused | red, expected |
| `ancestor_import_not_qualified_from_child_neg` (fence) | `p.c` writes `(p/g)` | refused | green |
| `ancestor_import_controls` | `p.c` imports `[z [g]]` itself; `p` holds `(export [z [g]])` and `p.c` imports `[p [g]]`; an outside module imports `[p [g]]` where `p` only imported it | 42; 42; refused | green |
| `private_submodule_outside_export_not_allowed_neg` | `p` holds `(mod- internal)`; an outside `x` holds `(export [p.internal [leaf]])`; `main` imports `[x [leaf]]` | `x` is refused. Rejects 7 | red (42) |
| `private_submodule_parent_export_control` | `p` itself holds `(export [p.internal [leaf]])`; `main` imports `[p [leaf]]`, and writes `(p/leaf)` | 42 on both | green |
| `private_submodule_cold_import_not_allowed_neg`, *three modes* | `main` holds `(import [p.internal [leaf]])` and names `p` nowhere else | refused. Rejects 6 | red (42) |
| `private_submodule_cold_qualified_not_allowed_neg` | `main` writes `(p.internal/leaf)` and names `p` nowhere else | refused | red (42) |
| `private_submodule_outside_glob_not_allowed_neg` | An outside `x` holds `(export [p.internal [*]])`; a second leg, `main` holds `(import [p.internal [*]])` | each refused | export: red, expected; import: green (§3.2) |
| `private_submodule_ancestor_level_neg` | `p` holds `(mod- a)`; `p.a` holds `(mod b)`; `p.a.b` defines `leaf`. `main` reaches `p.a.b` by import and by qualified reference; a sibling `p.x` does the same. A REPL leg: `/search leaf` from `user` | `main` refused on both routes; `p.x` yields 42 on both; `/search` offers no import of `p.a.b`. Rejects 9 | red, expected, on `main` |
| `private_submodule_cached_acceptance_revoked` | Without `--no-cache`: `p` holds `(mod internal)` and `main` imports from it, run once (42). `p` is edited to `(mod- internal)` and the program is run again | the second run is refused. A REPL leg: with both loaded, a save of `p` with `mod-` leaves `main` refused; a save back to `mod` restores it. Rejects 10 | red, expected. It discriminates the cache only once D3's cold cells are green |
| `private_submodule_closes_child_export` (fence) | `p` holds `(mod- c)` and a private `hid`; `p.c` exports it; `main` imports `[p.c [hid]]` | refused, naming the private submodule | green |
| `ancestor_is_no_dependency_edge` (fence; §9.3), `--run` and REPL | `p` holds `(mod c)`, `(mod d)` and `(import [p.c [f]])`; `p.c/f` calls `p.d/g`, which is 42; `main` calls through `p` | 42, and no output names a circular dependency. Rejects 11 | green |

- **Defect line for the reds:** the import and export from the child,
  `class=silent-accept locus=src/imports.rs found=S127
  owner=/dev`; the private-submodule cells, D3's line (§3.2).
- **Row AC-1's two falsifiers each have a cell.** `arch` grades the derived
  ancestors as asserted and names a cached acceptance that survives `mod`
  becoming `mod-`, and the acyclic program refused as circular. The first
  is `private_submodule_cached_acceptance_revoked` and its REPL leg, whose
  save back to `mod` also shows a refused accessor selected again. The
  second is the fence above: `arch`'s first delta would have turned it red,
  and it costs one fixture.
- **`dev`(`src/`)'s module test** holds the split the cells cannot see: the
  derived ancestors are read by reload selection and the cache closure, and
  by no order or cycle check
  ([load drive §5](../../design/int/s127-module-load-drive.md#5-lookup-dependencies-and-failure-records-row-ac-1)).
- **What this layer cannot show:** that one rule decides both routes. Row
  AC-1's convergence is structural and `review` reads it.
- **Wording.** Row AC-1 gives an import and a qualified reference one typed
  refusal for one cause, so sentences today's cells pin will change:
  `is not public in`, `has no member`, `is private to module` and `cannot
  import from private submodule`. No spec text fixes those sentences. The
  new cells assert the refusal and the module and name it concerns. When
  `dev`(types) builds the row, each existing cell that turns red on wording
  alone returns to `qa`, which re-points it to the names.

### 51. C-OVERLAP-REGISTRATION

**51.** A module is refused when two distinct value declarations are
exposed under one spelling in its scope and their inferred, generalised
schemes unify on type structure, with trait bounds disregarded. For
multi-signature declarations one unifying pair of constituent signatures
is enough. The refusal does not depend on any use of the spelling. Two
declarations that do not unify both stay candidates, and one terminal
reached twice is one declaration
([spec §8.6.4](../../spec/08-modules.md#864-module-scope-candidate-registration)).

- **Risk and harm:** a clash enters a program unnoticed and surfaces at a
  later, unrelated edit; or the rule refuses the operator-style overloads
  it exists to keep.
- **Wrong implementations:**
  1. refuse at the first ambiguous use only;
  2. refuse identical schemes and accept unifiable ones;
  3. treat differing bounds as disjoint;
  4. compare written signatures or the registration scaffold, so
     unannotated definitions always clash, or never do;
  5. compare before a dependency is typechecked;
  6. compare multi-signature declarations as wholes, or by their first
     signatures;
  7. apply the rule to some origins only;
  8. let a qualified use, or a third candidate that would match, rescue
     the pair;
  9. refuse a disjoint pair, or one terminal reached by two paths.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `overlap_unused_pair_refused`, *three modes* | `m` holds `(defn f [x] 1)`; `main` imports it and holds `(defn f [:Int x] 2)`; nothing uses `f`. REPL: the import, then the `defn` | refused; at the REPL the `defn` is refused and `(f true)` then yields 1. Control: the local named `g`. Rejects 1 and 2 | red (42) |
| `overlap_qualified_uses_do_not_rescue` | The same pair; every use is `(m/f 0)` or `(main/f 0)`. A second leg adds `(f true)`, which only `m/f` fits | refused in both. Rejects 8 | red |
| `overlap_origin_*`, one per row | Two imports; a glob import and a named import; the prelude and an unused local; an import and an export of two modules' `f` in a third module with no definition; an accessor and a trait method (§11.1); two traits' methods `render` of type `self -> Int`; a constructor `Mk` and an imported function `Mk` of the same type | each refused. Control per row: the second declaration renamed. Rejects 7 | red (probed: two traits' methods, the constructor) |
| `overlap_bounds_disregarded` | `m/f` is `[:Sh a x] -> Int`, `n/f` is `[:Ot a x] -> Int`; `Sh` is implemented for `Int` only and `Ot` for `Bool` only. A second leg: a trait method `self -> Int` and a function `Int -> Int` (§11.1) | refused. Rejects 3 | red (42) |
| `overlap_inferred_disjoint_control` | `m` holds `(defn f [x] (add-i64 x 1))`, `n` holds `(defn f [x] (if x 1 0))`; both imported | registers; `(f 40)` is 41 and `(f true)` is 1. Rejects 4 | green (42) |
| `overlap_inferred_through_dependency` | `m` holds `(defn f [x] (k/helper x))` where `k/helper` takes `Int`; `n` holds `(defn f [x] (add-i64 x 1))`; nothing is annotated | refused. Rejects 4 and 5 | red (42) |
| `overlap_polymorphic_against_concrete` | `m` holds `(defn f [x] x)`; `n` holds `(defn f [:Int x] 5)` | refused. Rejects 2 | red, expected |
| `overlap_any_constituent` | `m/f` has clauses `[Int]` and `[Int Int]`; `n/f` has `[Bool]` and `[Int Int]` | refused. Control: `n/f` with `[Bool]` and `[Bool Bool]` registers and all four calls select. Rejects 6 | red (42); control expected green |
| `overlap_disjoint_candidates_control` | `Int` and `Bool` single-parameter functions `f` from two modules; `[] -> Int` beside `[Int] -> Int` | both select by argument. Rejects 9 | green (3; 42) |
| `overlap_later_import_refused_repl` | REPL: `(defn f [:Int x] 2)`, then `(import [m [f]])` | the import is refused and `(f 0)` yields 2 | red, expected |
| `overlap_redefinition_refused_repl` | REPL: import `m/f` of type `Int -> Int`; `(defn f [:Bool x] 1)`; then `(defn f [:Int x] 2)` | the first `defn` registers; the redefinition is refused and `(f true)` still yields 1. Rejects a check made only at a first definition | red, expected |

- **Fences that already exist:** the one-terminal and tolerant cells of
  §11.2.
- **What this layer cannot show:** that every origin reaches one gate.
  The origin rows sample seven pairings of eight origins;
  [row OV-1](../../design/arch/interfaces.md#overlap-at-registration-row-ov-1)
  makes it one typecheck predicate asked at a cluster's end and before an
  installer writes; that convergence is structural and `review` reads it.
- **The diagnostic's content** is asserted by §15.6's cells, after the
  S127-Q4 ruling. The cells above assert the refusal only.
- **No diagnostic precedence, and no cell for one.** A use that is
  ambiguous between an overlapping pair is reported as the ambiguity, where
  it is met, and the overlap is reported once no use is ambiguous
  ([typecheck §5.3](../../design/typecheck/typecheck.md#53-overlap-at-registration-row-ov-1)).
  The specification orders neither. A cell whose fixture also uses the
  overlapping spelling in the same compile therefore asserts the refusal
  and never the overlap's wording; none of the cells above has an ambiguous
  use in the compile that is refused.
- **`overlap_any_constituent`'s control is red on T-MSIG** (§8.7) in its two
  binary legs. Until that defect is corrected, the control excludes a
  refusal of the disjoint pair only through its unary and qualified legs,
  and its `(f 0)` leg cannot tell the value 1 from a refusal until §13's
  repair.
- **Not allocated:** a dependency edited so that its scheme comes to overlap
  in a dependent
  ([row OV-1](../../design/arch/interfaces.md#overlap-at-registration-row-ov-1),
  timing). It is the same predicate reached by a recompile; the cached
  cell of condition 49 is the suite's evidence that a recompile re-asks.

### 52. C-PARENT-LOAD

**52.** A dotted source module is accessible only if each ancestor has
source and declares the next level with `mod` or `mod-`. Referencing the
child compiles its parent, and a failure in the parent is reported though
the program uses no member of it
([spec §8.1.1](../../spec/08-modules.md#811-naming-rules)). What a failing
parent does to a REPL session depends on the route; §15.1 states it as the
user ruled on 2026-12-07, in place of the single lock this sentence first
stated.

- **Risk and harm:** a module is reached around its parent, so the parent's
  privacy declaration is never read; a broken parent goes unreported until
  some other program loads it.
- **Wrong implementations:**
  1. read the parent's `mod` list without compiling the parent;
  2. check only the immediate parent, or only the first segment;
  3. require the declaration for `import` and not for a qualified
     reference or `export`;
  4. lock for the requested module's failure and not for its parent's;
  5. read the declaration when the child loads and never again, so a child
     stays reachable after a save removes it
     ([load drive §2.5](../../design/int/s127-module-load-drive.md#25-a-child-whose-declaration-a-save-removes);
     REPL §14.2 step 3).

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `undeclared_child_not_accessible_neg`, *three modes* | `p.cl` declares nothing; `p/c.cl` defines `f`. Legs: `(import [p.c [f]])`, `(p.c/f)`, `(export [p.c [f]])` in a third module | each refused. Control: `p` holds `(mod c)`, 42. Rejects 3 | red (42) |
| `child_without_parent_source_neg` | `p/c.cl` alone. A second leg: `a.cl` declares `b`, `a/b.cl` declares nothing, `a/b/c.cl` defines `f` | each refused. Rejects 2 | red (42) |
| `parent_failure_reported_through_child`, *three modes* | `p` holds `(mod c)` and a function that does not typecheck; `main` uses only `p.c/f`, by import and by qualified reference | the output names `p`'s file and its error, and the `--run` and `--link` compiles fail. Control: `p` repaired, 42 and no diagnostic. Rejects 1 | red (42, silent) |
| `mod_child_with_failing_parent_locks` | REPL: `/mod p.c` with that `p` | the session is locked and the lock names `p`'s file; a save that repairs `p` releases it. Control: `tests/repl_persist.rs::mod_load_failure_locks_session_until_its_save_compiles`. Rejects 4 | red: no lock, `(f)` yields 42 |
| `startup_child_with_failing_parent_locks` | A module loaded at startup references `p.c` | locked at startup, naming `p`'s file | red: `(g)` yields 42 |
| `removed_declaration_retires_child` (§9.3) | REPL: `p` holds `(mod c)` and `(defn keep [] 1)`. Turns: `(p/keep)`, `(p.c/f)`; a save of `p.cl` without the `mod` and with `keep` returning 2; `(p/keep)`, `(p.c/f)`; a save that restores the `mod`; `(p.c/f)` | 1 and 42; then 2, and `(p.c/f)` refused; then 42. Control: the first save keeps the `mod`, and `(p.c/f)` yields 42 after it. Rejects 5 | red: 42 after the removal |
| `removed_declaration_fails_dependent_until_restored` (§9.3) | REPL: a file module `q` defines `h` as `(p.c/f)`; `user` imports `h`. The same two saves of `p.cl` | after the removal the session is locked and the lock names `q`'s file; after the restoring save `(h)` yields 42. Rejects 5 | red: `(h)` yields 42 throughout |

- **Released on 2026-12-07:** the two cells held on S127-Q3 are allocated
  in §15.2 and §15.3. The REPL legs of
  `parent_failure_reported_through_child` require that the referencing
  turn prints no value (§9.3); what follows that turn is §15.2's.
- **The fixture of the two retirement cells** shows `p` loaded before the
  save and the save seen after it, through `keep`. Without that a cell
  could pass on a session that never reloads `p`.
- **`dev`(`src/`)'s module tests:** retirement's selection as a pure step,
  and a save of `p.cl` that does not parse, which leaves no table under
  `p`. At this layer that save locks the session on `p`'s own failure, so
  no solution cell can tell the two apart.
- **The failing compile is a design guard, not spec text.** Spec §8.1.1
  requires the report;
  [row SM-1](../../design/arch/interfaces.md#declarations-before-the-child-row-sm-1),
  item 3, makes the parent's failure the program's failure in `--run` and
  `--link`.

### 53. C-NESTING-LIMIT

**53.** Code nested beyond the implementation's limit is refused with a
compile-time error located at the offending form. The limit covers source
nesting and nesting produced by macro expansion. Code within the limit
compiles ([appendix C §C.7](../../spec/appendix-c-nfr.md)).

**Parameters** ([row NL-1](../../design/arch/interfaces.md#the-compilation-nesting-limit-row-nl-1)):
the limit is `cranelisp_frontend::COMPILATION_NESTING_LIMIT`, 512. It
bounds a form's bracket nesting, as read and as expanded, and the nesting
of the tree built from the form. The AST build refuses; the reader, the
quote lowering and the expander bound their own recursion with the same
constant. `N` below is that constant. It is not in source yet, so the
cells read 512 from one constant in the test helpers; `test` replaces it
with the crate's when `dev`(frontend) lands it, and the boundary cell
fails if the two ever differ.

- **Risk and harm:** the compiler ends on a signal with no location, and at
  the REPL takes the session with it (1067, C-INDEX-DEPTH).
- **Wrong implementations:**
  1. raise the stack and state no limit, so a deeper form still ends the
     process;
  2. check at the AST build only, after a reader or expander pass that has
     already overflowed;
  3. check in the reader only, so expanded code is not counted;
  4. count applications and recurse unchecked through another shape;
  5. report the refusal with no location, or at the file's first form;
  6. refuse code well within the limit;
  7. bound one thread's walk and leave another's, such as the index
     worker's or a REPL turn's;
  8. refuse a macro's over-deep result and then walk it without a bound, to
     release it or to report it.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `nesting_limit_boundary`, *three modes* | Nested application, the deep form on the third line, at each depth from `N - 8` to `N + 1` | one boundary: every depth up to some `d` compiles and yields its value, every depth past it is refused, and `d` is within 8 of `N`. A refusal is exit 1 with an error located on the third line, no `stack exhausted` and no signal. At the REPL the following turn evaluates. Rejects 1, 5 and 6 | red: `stack exhausted`, exit 139 |
| `nesting_far_beyond_limit_refused` | Depth `100 × N`, and 200,000 | the same refusal. Rejects 2 | red (exit 139) |
| `nesting_limit_each_shape_*` | A vector literal, a quoted list, nested `let`, nested `fn` and a nested type annotation, each at 4 levels, at 100 and at `4 × N`. **The annotation fixture nests in the annotation alone** (§9.3): a parameter annotation `:(Vec (Vec … Int))` on a function that is never applied | at 4 and at 100 each compiles; at `4 × N` each is refused with a location; none ends on a signal. Rejects 4 and 6 | green at 4; red at 100 (1067) and at `4 × N`. The corrected annotation cell is green at 100 |
| `nesting_limit_expanded_code*` | Shallow macros whose composition nests past `N`; a second leg splices the deep result below a shallow call | refused, located at the macro call. Controls: 4 levels and 100 levels compile to their value. Rejects 3 | red; the 4-level controls green; the 100-level controls red (1067) |
| `nesting_macro_result_*` (§9.3) | One macro whose result an imported helper builds by iteration, nested 4, 100, `4 × N` and 200,000 levels | at 4 and 100 the program yields its value; at `4 × N` and 200,000 it is refused, located at the macro call, with no signal. Rejects 3 and 8 | green at 4; red beyond (60 levels already end the process) |
| `nesting_over_limit_file_imported_repl` | REPL: import a module whose file exceeds the limit | the turn is refused naming the file; the following turn evaluates. Rejects 7 | red, expected |
| `flat_quoted_list_never_ends_process` | A flat quoted list of 400 elements, and one of 3,000 | 400 compiles; 3,000 compiles or is refused with a location; neither ends on a signal | red: 400 elements exhaust the stack |
| `breadth_within_limit_compiles` (diagnostic observer) | A `let` of 2,000 bindings; a vector literal of 5,000 elements | each compiles to its value | green |

- **One limit, two message texts.** The frontend's gate and the binary's
  two walks each word the refusal
  ([load drive §6.1](../../design/int/s127-module-load-drive.md#61-the-two-walks-that-count-before-the-gate)).
  Delivered (§9.3): `nesting_limit_boundary`, `nesting_limit_expanded_code` and
  `nesting_macro_result_*` each assert that the refusal states the limit's
  value and does not read `macro expansion depth limit`. That is a design
  guard of row NL-1, not specification text; the rest of the wording is
  `dev`'s.
- **The 200,000-level macro result bounds wrong implementation 8.** A
  release that recurses over a 200,000-level value ends the process today
  on the main thread (§8.7). If that leg alone stays red once the limit is
  built, the walk is the release, and the defect is intrinsics'.
- **Within-limit reds are 1067's** (§8.7): the 100-level shape cells that
  stay red (vector, quote, `let` and `fn`), the two 100-level expansion
  controls, the 100-level macro result and the 400-element flat list carry
  `class=input-depth-stack-exhaustion locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr
  found=S124 owner=/dev`, with the stage marked provisional (§9.3).
  The limit's cells cannot be accepted clause by clause until those are
  green: today every red of this condition is the same `stack exhausted`.
- **Withdrawn: the nested-pattern shape** (§9.2). **Not sampled:** the other
  node kinds the tree builder recurses through, such as `if` and `match`
  arms. `dev`(frontend)'s module test enumerates the gate over every node
  kind; a solution cell per kind would repeat one observation.
- **A flat quoted list counts as nesting today**, because its lowering
  nests once per element; `arch` reported that to the user as a
  consequence of the lowering. The cell therefore fixes no element count
  as the boundary. It requires that a list within the limit compiles and
  that no length ends the process.
- **Existing cells.** 1067's four cells (depths 48, 64 and 100) are within
  the limit and stand. C-INDEX-DEPTH's 64-level leg is within it. Its
  512-level leg is past it for a quoted list, so the index worker meets a
  refusal there; the cell requires only that the session survives, and
  stands. Together the two legs reject wrong implementation 7 for the
  index worker.
- **What this layer cannot show:** headroom between the limit and the
  stack on every host and profile, and every walk whose recursion grows
  with something other than nesting. `arch` holds the first as measured on
  the debug build and the second as asserted; the boundary cell and the
  observer are their falsifiers in the profile that runs them. A program
  within the limit that exhausts a stack is a defect of that walk.

### 54. C-DEP-ORDER

**54.** Within a cluster a definition is checked and generalised before the
definitions that use it, whatever the textual order; a mutually recursive
group is generalised for its outside callers and is monomorphic inside
itself ([spec §3.5.2](../../spec/03-types.md#352-two-pass-checking)).

- **Risk and harm:** moving a helper below its users breaks a program.
- **Wrong implementations:** generalise in textual order (today);
  generalise the whole cluster as one group, which refuses a helper used
  at two types; generalise inside a recursive group.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `helper_after_users_generalised`, `--run` and one REPL `begin` | `a` calls `(id 40)`, `b` calls `(id true)`, then `(defn id [x] x)` | 42 | red: `expected primitives/Int, got primitives/Bool` |
| `helper_after_users_constrained` | The same with a constrained helper | compiles to its value | red, expected |
| `helper_before_users_control` | `id` first | 42 | green |
| `recursive_group_generalised_outside` (fence) | A mutually recursive pair, polymorphic in one parameter, called at `Int` and `Bool` from `main` | 42 | green |
| `recursive_group_monomorphic_inside_neg` (fence) | `f` calls `g` at `Bool` and at `Int`; `g` calls `f` | refused as a type mismatch | green |

- **Defect line for the reds:** `class=wrong-reject
  locus=crates/cranelisp-typecheck/src/program/body.rs found=S127
  owner=/dev`, provisional: `design` reads the cause as the body-boundary
  writeback ([monomorphisation §8](../../design/typecheck/monomorphisation.md)),
  and `qa` did not observe the seam. Grade C: reordering is a workaround.

### 55. C-IMPL-FIXED

**55.** A conventional trait may declare one impl-fixed variable,
`(deftrait (Lookup [a]) …)`. Each impl determines one binding for it,
shared by its methods and inherited defaults; a constraint may fix or
relate it, `:(Lookup Int) s`; a definition's requirement on it is kept in
its scheme and checked at each concrete call before specialisation
([traits §7.1, §7.3.6, §7.4.1, §7.8, §7.10](../../spec/07-traits.md);
[REPL §1.4](../../repl/spec/01-display-format.md),
[§18.6 and §18.7](../../repl/spec/18-redefinition.md)).

**Implementation is carried by the user's ruling of 2026-12-07.** The
cells are written now and stay red.

- **Risk and harm, ranked:** a call whose receiver's binding differs from
  the requirement is specialised and run on a value of the wrong type; an
  impl with two bindings makes a method's type depend on which method was
  checked first; a caller-chosen variable is narrowed through the new
  mechanism.
- **Fixture, shared, with no library:** `Lookup` as declared in §7.1;
  `IntBox` and `StrBox` with impls whose bodies determine `Int` and
  `String`; `(Wrap t)` with an impl whose binding is `t`;
  `(defn has-zero? [:Lookup s] (contains? 0 s))`. A bare bound on a trait
  declared with a parameter is refused since the ruling of 2026-12-16; the
  fixture is restated in the
  [S130 delta](s130-evidence-delta.md#139-the-bare-bound-is-refused-q-0014-a-q-0005-a).
- **Fixture rule for a negative cell:** it first obtains a value through an
  accepted declaration and impl in the same session or file. A negative
  cell that could pass because the declaration itself is refused is not
  accepted.

| Cell | Requires | Rejects |
|---|---|---|
| `impl_fixed_declaration_accepted` | The bracketed head is accepted; entering `Lookup` shows the bracketed binder; a bracketed head on an `impl` is refused; a method with no occurrence of the implementing type is refused with the occurrence reason | parsing the head as a constructor variable |
| `impl_fixed_binding_inferred_and_dispatches`, REPL and `--run` | `(contains? 0 (IB 0))` and `(contains? "x" (SB "x"))` yield their values with no annotation on the needle | requiring an annotation |
| `impl_fixed_undetermined_or_conflicting_binding_neg` | An impl whose bodies never determine the binding is refused; an impl whose two methods determine `Int` and `String` is refused; an inherited default shares the impl's binding | one binding per method |
| `impl_fixed_overlap_bindings_agree` | Beside the `(Wrap t)` impl, an exact `(Wrap Int)` impl binding `String` is refused and one binding `Int` is accepted | selecting by the binding |
| `impl_fixed_constraint_forms_equivalent` | `has-zero?` and its `:(Lookup Int)` twin accept `IntBox` and `(Wrap Int)`; `member?` relates the needle to the receiver; a wrapper of `has-zero?` carries the requirement | dropping the equation at generalisation |
| `impl_fixed_contradiction_refused_at_definition_neg` | `contradictory?` of §7.8 is refused when defined, never called | deferring to a call |
| `impl_fixed_call_checked_before_specialisation_neg`, REPL and `--run` | `(has-zero? (SB "x"))`, the wrapper on `StrBox`, and `(contains? 0 (SB "x"))` are type errors at the call; nothing runs and no codegen error appears | checking after monomorphisation |
| `impl_fixed_caller_chosen_variable_not_narrowed_neg` | A method with a second, undeclared variable: an impl that narrows it is refused | routing every variable through the binding |
| `impl_fixed_display_pasteable` | The method's primary line is the one §7.10.2 gives; that `Fn` type is accepted as an annotation; `/sig has-zero?` shows the applied constraint of REPL §1.4 | a display the reader refuses |
| `impl_fixed_reimpl_preserves_binding` | A re-`impl` with the same binding replaces dispatch; one with another binding is rejected and the prior impl still answers | replacing the binding under checked callers |

- **Today:** every cell is red at the declaration: `parse error:
  constructor variable must be a symbol`. Only the first fails on its own
  clause.
- **Acceptance now** is that each cell is red with that diagnostic and
  that its fixture matches the spec's text. Clause-by-clause acceptance
  belongs to the sprint that builds the feature (§11.4).
- **Not allocated:** more than one bracketed binder, and a head that mixes
  a constructor variable with one. The spec does not specify them.

## 13. Evidence delta for `test`: second dispatch

One dispatch. Ranked by harm. Every cell is solution evidence through the
binary, has a `// spec:` line, runs with no standard library, and stands
beside the control named. Name stems take the `s127_` prefix; `test`
chooses the file. Each mechanism and its probe is in §8.8.

**Rule for every cell here.** A process value a cell requires is never 1,
the exit status of a refused compile, and a cell that requires a value also
asserts that no diagnostic is printed.

### 13.1 C-KEYED-CALL: a call never reaches a function its carrier does not name

**Safety fence** for the rule of
[compile-to-module §19](../../design/backend/compile-to-module.md#19-direct-calls):
a direct call reaches the function its carrier names, or it is refused.

- **Risk and harm:** a function runs on arguments of another function's
  types; the same program gives different outcomes by mode.
- **Wrong implementations:**
  1. keep a tail narrowed to the unit's own module, which still calls the
     local `f`;
  2. remove the tail for bare application and leave it on another path, so
     `--link` or the REPL still differs;
  3. refuse with a message that names the local function or an instance
     key.
- **What the layer below proves, and does not:** `dev`(backend)'s unit
  cells build the carrier by hand and prove each arm of the match. They
  cannot show that the pipeline's own carrier for this call names the
  template, which is the step `design` read and did not run.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `keyed_miss_call_never_runs_another_function`, *three modes* | §8.7's subject: `m` holds `(defn f [:(primitives/Vec a) x] (primitives/vec-len x))`; `main` imports it, defines `(defn f [:primitives/Int x] (primitives/add-i64 x 100))` and calls `(f [1 2])` | one of two outcomes, and no other: the value 2 with no diagnostic; or a refusal (exit 1; at the REPL an error in that turn and no value) whose text names `m/f` and holds neither `undefined function: f` nor `Verifier errors`. Rejects 1, 2 and 3 | red: a value other than 2 under `--run` and `--link`; `undefined function: f` at the REPL |
| `keyed_miss_call_arity_never_runs_another_function`, `--run` | `m` holds `(defn f [x y] 41)`; `main` defines `(defn f [:primitives/Int x] 2)` and calls `(f true false)` | the same two outcomes, with the value 41 | red: `Verifier errors` |
| Control | The three legs of `s127_polymorphic_import_beside_local_controls` (exist) | 2 | green |

- **Defect line:** `class=spelling-keyed-decision
  locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call
  found=S127 owner=/dev`.
- **Why two outcomes.** §19 refuses the call until typecheck mints the
  instance; afterwards the program yields its value. The fence holds under
  either order of the two corrections. The cells of 1075 require the value
  alone and turn green only with typecheck's.
- **`names m/f` is a design guard**
  ([§19.2](../../design/backend/compile-to-module.md#192-the-calls-arms);
  [REPL §5.5](../../repl/spec/05-error-presentation.md#55-compiler-stage-diagnostics-name-user-facing-subjects)).
  The rest of the wording is `dev`'s.
- **Not allocated:** the value position. Each of its three reads refuses
  today with a message that names the wrong fault (§19.3), a grade D face;
  `dev`'s unit cells in `fn_as_value/keyed_miss_tests.rs` hold it.

### 13.2 C-IMPORT-NAME: an import by name never binds a function of the unit

**Acceptance evidence** for
[compile-to-module §19.4](../../design/backend/compile-to-module.md#194-imports-cannot-bind-a-unit-function).

- **Risk and harm:** a user function named like a host symbol is called in
  the host's place, or the legal program that defines it is refused.
- **Wrong implementations:**
  1. refuse a unit function whose name equals an import's, which refuses a
     legal program;
  2. reserve the spelling for definitions and leave lambda or wrapper
     bodies under the written name;
  3. correct the import-after-definition order and leave a definition
     named like an intrinsic that is declared first;
  4. correct one unit and leave the modes different.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `host_import_named_like_unit_function_repl` | REPL: `(defn discover-tests [v] (primitives/discover-tests v))`, then `(primitives/vec-len (discover-tests []))` | `:primitives/Int 0`, exit 0, no `stack exhausted`. Rejects 1 | red: `stack exhausted`, exit 139 |
| `host_import_renamed_control_repl` | The same body named `wrapper-dt` | `:primitives/Int 0` | green |
| `unit_function_named_like_intrinsic`, *three modes* | `(defn vec-push-grow [:primitives/Int a :primitives/Int b] 0)` in a program that pushes nine times onto `[1 2]` and takes the length | 11, no diagnostic. Rejects 1, 3 and 4 | red under `--run` (`is defined in this module, not an intrinsic`); green at the REPL; `--link` not probed |
| `unit_function_named_like_intrinsic_other_signature`, `--run` and REPL | The same with `(defn vec-push-grow [:primitives/Int a] 0)` | 11, no diagnostic | red in both (`failed to declare function`) |
| `unit_function_intrinsic_renamed_control` | The first definition named `wrapper-ctl` | 11 | green |

- **Defect line:** `class=spelling-keyed-decision
  locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call
  found=S127 owner=/dev`.
- **The subject has no `--run` or `--link` leg.** `discover-tests` is
  refused outside the REPL (§8.8), so the three-mode leg §19.5 proposes
  cannot be built. The intrinsic cells carry the batch modes.
- **Fixture property.** `vec-push-grow` must be a name of the intrinsics
  catalog and its first signature must match the catalog's, or the cell
  passes without meeting the defect. The cell's comment says so.
- **`dev`(backend)'s unit cells hold what no program was found to reach,
  and the names' own properties** (§19.5): the slotless extern and the
  vec-op fallthrough, each as a subject and renamed control; a unit
  function under each catalog name; the linkage check's detection proof
  with its silent leg; the census that no in-tree import name carries the
  marker; a planted platform name that carries it, refused.
- **Wrong implementation 2 is held by `dev`'s injective-naming cells,** not
  by a solution cell. A label spelled like a wrapper is reachable and
  refused today (§8.8), but its fixture must embed the byte offsets of
  another form, so a solution cell would break on any edit of its own
  source and would pass for any naming that merely differs. The unit cell
  calls the naming function with the colliding inputs. Likelihood is
  negligible and the face is a refusal, never a wrong call.
- **Asserted, not evidenced here:** that every declaration goes through the
  naming function and the one import declaration. §19.4 names the
  falsifier, a `declare_function` call outside the two, and `review` runs
  that search.

### 13.3 Repairs and re-pointed lines

| Item | Change | After it |
|---|---|---|
| `s127_polymorphic_import_beside_local_by_arity` | `m` holds `(defn f [x y] 41)`; the cell requires 41 and no diagnostic | red on `Verifier errors`. It then carries 1075's line below |
| `s127_multi_signature_candidates_select_by_any_clause` | The unary clauses yield 11 and 13, the binary clauses 12 and 14; `(f 0)` requires 11 and `(f 0 0)` requires 12 | red on its unary leg, with T-MSIG's line |
| `overlap_any_constituent_disjoint_control` | Its `(f 0)` leg requires a value other than 1 | green |
| The thirteen 1075 cells (§8.8) | Line `class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 owner=/dev` | no colour change |

### 13.4 Cells for restored annotations

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `overlap_renamed_import_refused` (condition 51, wrong implementation 7) | `m/f` and `n/g`, both `Int -> Int`; `main` holds `(import [m [(f h)] n [(g h)]])` and uses neither | refused. Rejects a comparison keyed on the declared name where the exposed spelling is required | red (probed: exit 7) |
| `overlap_renamed_export_refused` | The same pair through `(export [m [(f h)] n [(g h)]])` in `x`; `main` imports `[x [h]]` | `x` is refused | red (exit 7) |
| `overlap_renamed_disjoint_control` | `n/g` takes `Bool`; both routes | `(h 0)` and `(h true)` each select: 42 | green |
| `lookup_lists_admitted_candidates_and_unconstrained_use_is_ambiguous` (REPL §4.1.11) | REPL: import `a/f : (Fn [Int] Int)` and `c/f : (Fn [String] String)`; turns `f`, `(f 1)`, `(f "x")`, `(let [g f] 0)` | lookup prints both primary lines and no ambiguity; the two calls yield 1 and `"x"`; the last turn is refused as ambiguous and names `a/f` and `c/f` | green |

- The renamed reds are for a ruling that is not built and carry no line.

### 13.5 Not allocated to `test`

- **Cache restore** (§8.8): `dev`(backend)'s module tests. One restores a
  compiled unit and finds every target's address under the reserved
  spelling (§19.5). One restores an object that lacks a target's symbol and
  finds that target absent from the returned addresses; the cache-load
  error is the binary's, on that absence (module-caching design §8;
  corrected 2026-12-09, §19.30: this line first asked the backend for the
  error). The restore cells of `tests/cache.rs` run a
  restored program to its value, so a restore that reads the wrong spelling
  fails them; no new solution cell.
- **The suite after the backend's change-set** is the falsifier of §19.1's
  claim that no correct program reaches the tail. `qa` reads it at the
  gate: a cell newly red with the §19.2 refusal refutes the claim.
- **Typecheck's reader** is evidenced by the thirteen 1075 cells.

### 13.6 Held and residual

- **Held then, released since:** the cells of S127-Q3 and the content
  assertions of S127-Q4. §15 allocates them.
- **Residuals for the user's acceptance at the checkpoint:**
  - trait re-declaration with a changed impl-fixed binder has no cell and
    none is allocated while S127-Q2's implementation is carried;
  - the platform direct-extern import and the lambda spelling were not
    probed (§8.8);
  - the `--link` leg of `unit_function_named_like_intrinsic` was asserted
    and not probed when this was written; it was observed red at
    acceptance (§13.8).

### 13.7 Completion criteria for `test`

- Each cell of §13.1, §13.2 and §13.4 exists under its stem, or is returned
  with the spellings tried.
- A focused run of the touched binaries is reported by name: each red with
  the diagnostic it failed on, each control green, no test-target warning.
  A red that fails in setup, or on another clause than stated, is reported
  as such.
- A red for a defect carries the line given. A red for a ruling that is not
  built carries none.
- The three repairs of §13.3 are made, and the two repaired subjects are
  seen red on the diagnostic stated.
- `python3 tests/plan/spec_link_check.py` reports no anchor in a touched
  file.
- No cell is deleted or ignored.

### 13.8 Acceptance

**§13 is accepted** (`qa`, 2026-12-07). `qa` ran the three touched binaries
with `tests/spec_10_io.rs`: the three match `test`'s report (369 cells, 304
passed, 65 failed), with no test-target warning.

- **Each red fails on its clause:** a value other than 2 and `undefined
  function: f` (§13.1); `Verifier errors` (the arity fence and the repaired
  arity cell); `stack exhausted` with no exit status (§13.2's subject);
  `is defined in this module, not an intrinsic` under `--run` and `--link`,
  and `failed to declare function` in both modes (§13.2); the unary type
  mismatch (T-MSIG's repaired cell); exit 7 where a refusal is required
  (§13.4).
- **Every control is green,** with the repaired `(f 0)` leg and the REPL
  §4.1.11 cell.
- **`unit_function_named_like_intrinsic` is red under `--link`,** which §13.2
  had asserted and not probed.
- **The two refusal and value clauses of §13.1 are proven to detect** on
  planted transcripts, with their silent legs
  (`s127_keyed_refusal_clause_detection`,
  `s127_call_value_clause_detection`). The product does not refuse yet, so
  the refusal branch is unobserved on product output.
- **`test`'s count return is upheld; the allocation's arithmetic was
  wrong.** §8.8 said nine `s124_1075_*` cells. Six are subjects; the other
  three of the S124 register's nine are `s124_1065_prelude_bind_*` in
  `tests/spec_10_io.rs`, which `qa` named nowhere. Thirteen cells carry
  1075's line (§8.8).
- **One return, and it blocks nothing:** the three `s124_1065_prelude_bind_*`
  cells still carry the superseded line. `test` re-points them to §13.3's
  line. They are red on `undefined function: bind`; that they share 1075's
  seam is `design`'s reading
  ([monomorphisation §3.1](../../design/typecheck/monomorphisation.md#31-components))
  and was not observed by `qa`.

## 14. Phase 3 readiness

**Evidence is settled for every surface whose design is approved. The
implementation phase can build against it, subject to the user's acceptance
of the residuals below.** This is `qa`'s adequacy position, not the phase
approval.

**Settled: each has cells accepted red on their clause, beside green
controls.**

| Work | Cells | Section |
|---|---|---|
| Access rule, row AC-1: D1, D3, the re-export's faces, import locality | conditions 49 and 50 | §6, §12 |
| Definition and export of one name | condition 48 | §12 |
| Overlap refused at registration, row OV-1 | condition 51, with the renamed pair | §12, §13.4 |
| Parent declaration and load, row SM-1, with retirement | condition 52, less its held cells | §12 |
| Compilation nesting limit, row NL-1, with 1067 and the index worker | condition 53, C-INDEX-DEPTH | §12, §9.1 |
| Dependency-order generalisation; types declared later | condition 54, C-FORWARD-TYPE | §12, §9.1 |
| Typecheck's collector reads the verdict (1075); T-MSIG | thirteen cells; three cells | §8.8, §13.3 |
| Backend: the call's arms and the names, §19 | C-KEYED-CALL, C-IMPORT-NAME | §13.1, §13.2 |
| Mount import; 1080; 1097; ACT-0985 items 1 to 3; the generated `defmacro` diagnostic | §9.1 rows 2 to 7; §9.3 rank 7 | §9 |
| Carried from S126, unchanged | the register's other rows | §8.5 |

**Module evidence `dev` owes in its change-sets** is listed in §10: the
backend's unit cells and cache-restore tests, the nesting gate over node
kinds, retirement's selection and both re-anchoring sites, row SH-1's
codegen-failure path, and the re-fixtured coexistence tests.

**Held on the user at the checkpoint. The user ruled S127-Q3 and S127-Q4 on
2026-12-07 and accepted residuals 1 to 9; §15 allocates the released cells
and §11.5 discharges residual 4's census. ACT-0985 decision 4 is still
open.**

- **S127-Q3:** the lock after a REPL `import` or qualified reference whose
  parent fails; the lock after a save whose rebuild first loads a failing
  parent; the active module and prompt after a save removes its
  declaration. `dev`(`src/`) builds none of the three behaviours before the
  ruling.
- **S127-Q4:** what an overlap refusal says. Condition 51's 41 cells assert
  the refusal only.
- **ACT-0985 decision 4:** whether a method signature may constrain a
  non-`Self` variable.

**Residuals for the user's acceptance.**

1. **Condition 55 is not accepted clause by clause.** Ten cells are red at
   the declaration. The user carried the implementation of S127-Q2.
2. **Condition 53's limit, location and message assertions have never
   run.** Every red there is the same stack exhaustion. They are first
   observed when the limit is built.
3. **Unreached second assertions:** `in expansion of` on the generated
   `defmacro` cell, and the refusal branch of §13.1 on product output.
4. **The contrary-test list is by inspection** and the nested-fixture count
   is a bound (§11.4). The census over the suite's fixtures is `qa`'s,
   before the refusal is built.
5. **No full suite run since the opening.** The register's 258 to 260 is
   arithmetic over focused runs.
6. **Not probed:** the platform direct-extern import and the lambda
   spelling (§8.8). `dev`(backend)'s unit cells hold both.
7. **No cell, none allocated:** trait re-declaration with a changed
   impl-fixed binder; the multi-entry composition row of modules §8.3.11;
   `--link` for §9.1 rows 1 to 7.
8. **Asserted, with a named falsifier:** that every backend declaration
   goes through the naming function and the one import declaration
   (`review`'s search); that no correct program reaches the direct-call
   tail (the suite after the backend's change-set); 1075's seam for the
   three `bind` cells.
9. **Cache restore's silent skip** is a lead with no face (§8.8).

## 15. Evidence delta for `test`: third dispatch

**The user's rulings of 2026-12-07 release every cell §13.6 and §14 held.
`test` writes the cells of §15.2 to §15.6, the rewrites of §15.7 and the
re-points of §15.8 in one dispatch.** The rulings are in the
[sprint Notes](../../sprints/archive/sprint-127.md#notes); `spec` recorded them in
[§8.5.4 edge 5 and §8.6.4](../../spec/08-modules.md),
[§5.13.2](../../spec/05-definitions.md#5132-repl-input-boundary-and-begin-clusters)
and [REPL §14.2 and §14.5](../../repl/spec/14-file-watching.md);
`design`(int) aligned
[load drive §2.3 and §2.5](../../design/int/s127-module-load-drive.md#23-a-failed-ancestor-fails-the-attempt).
Written from those sources and from probes of the `66561a42` debug binary.

Standing rules for every cell here: a required process value is never 1; a
value cell asserts that no diagnostic was printed; a refusal cell asserts
that no value was printed; each cell names the control that passes today.

### 15.1 Condition 52 as ruled

**52, last sentence replaced.** At the REPL a failing parent has three
outcomes, by route:

1. **`/mod`** locks the session and names the parent's file. Unchanged:
   `mod_child_with_failing_parent_locks` and its control hold it.
2. **An `import` or qualified-reference input** is refused as that form
   only. The session continues as if the form had not happened and is not
   locked (§8.5.4 edge 5). The same holds when the requested module itself
   fails.
3. **A save whose rebuild first loads a failing parent** reports the failed
   rebuild, leaves that module's definitions unavailable, permits unrelated
   code turns and does not lock (REPL §14.5, save-route exception).

A save that removes the active module's declaration moves the session to
the entry module with a warning, or to `user` when the retired module is
the dotted entry (REPL §14.2).

- **Wrong implementations, added to §12's five:**
  6. lock on route 2 or 3, as route 1 does;
  7. refuse the form and keep what its load registered: the requested
     module, a compiled dependency of it, a watcher entry or the written
     `import`;
  8. never lock on a save that newly loads a failing module, parent or not;
  9. on route 3, permit a turn that reaches the failed rebuild, or
     regenerate its file;
  10. leave the prompt in a module that no longer exists, or always go to
      `user`;
  11. create `user` at any other moment of a dotted-entry session.

Shared fixtures. **P:** `p.cl` holds `(mod c)` and a function that does not
typecheck; `p/c.cl` holds `(defn f [] 42)`. **P-good:** the same with the
function repaired. **B:** `b.cl` holds `(import [d [k]])`, `(defn x [] 7)`
and a function that does not typecheck; `d.cl` holds `(defn k [] 9)`.
Saves are made by a `/sh` turn unless a cell says idle.

### 15.2 A code turn that meets a failing parent or module

All in `tests/s127_module_rules.rs`, REPL only.

| Cell | Turns | Requires | Today |
|---|---|---|---|
| `repl_import_failing_parent_refused_input_only` | P. `(import [p.c [f]])`; `(primitives/add-i64 1 2)`; `(defn other [] 3)`; `(other)` | turn 1 prints a diagnostic naming `p` and its type error, and no value; then 3, the definition, 3; no turn is refused as locked; at exit `user.cl` holds `other` once and no `p.c`. Rejects 6 and 7 | red: turn 1 is silent and `user.cl` holds the import |
| `repl_qualified_reference_failing_parent_refused_input_only` | P. `(p.c/f)`; then the same three turns | the same; turn 1 prints no 42. Rejects 6 | red: 42 |
| `repl_failing_requested_module_refused_input_only`, *import and qualified legs* | B. `(import [b [x]])` or `(b/x)`; then the same three turns | the same, naming `b`; `user.cl` holds no `import` of `b` | expected green on the continuation (probed for the two routes); the file leg is not probed |
| `repl_refused_turn_leaves_nothing_loaded` | P. `(p.c/f)`; `/sig p.c/f`; a save of `p/c.cl` with `f` returning 43; a save of `p.cl` with a different failing function | `/sig` prints no signature of `f`; neither save prints `[updated:` or `[errors:`. Rejects 7 | red: `/sig` prints `p.c/f` |
| `repl_refused_import_discards_compiled_dependency` | B. `(import [b [x]])`; `/sig d/k`; a save of `d.cl` with `k` returning 10 | `/sig` prints no signature of `k`; the save prints nothing. Control: `b` repaired, and the same save prints `[updated: d.cl]`. Rejects 7 | not probed |
| `repl_refused_turn_succeeds_after_parent_is_fixed` | P. `(p.c/f)`; a save of `p.cl` repaired; `(p.c/f)`; `(import [p.c [f]])`; `(f)` | refused; the save prints nothing; then 42, the import, 42 | red: 42 at turn 1 |
| `repl_parent_load_controls` | P-good. The turns of the first two cells | 42 where the reference is evaluated; the import is bound and written once | green |

- **The turn's own refusal** is already held by the REPL legs of
  `parent_failure_reported_through_child` (§12). These cells add what
  follows it.
- **"Names `p`"** means the output holds `p.cl` or the module name `p` as a
  word, and the text of `p`'s own type error. The cell does not assert the
  word `chained`.

### 15.3 A save whose rebuild first loads a failing parent

Fixture **S**: P, and `x.cl` holds `(defn xf [] 1)`; `y.cl` holds
`(import [x [xf]])` and `(defn yf [] (xf))`; `z.cl` holds `(defn zf [] 5)`.
The session's entry is `user`, with no backing file. Opening turns:
`/mod y`, `(yf)` yields 1, `/mod z`, `(zf)` yields 5, bare `/mod`. So `x`,
`y` and `z` are loaded, `p` is not, and `user` depends on none of them. **The save** rewrites `x.cl` as `(defn xf [] (p.c/f))`.

| Cell | After the save | Requires | Today |
|---|---|---|---|
| `save_first_loading_failing_parent_reports_and_continues` | `(primitives/add-i64 1 2)`; `(defn other [] 3)`; `(z/zf)` | the save prints `[errors: x.cl]` with `p` named in its detail; then 3, the definition, 5; nothing is refused as locked. Rejects 6 | red: `[updated: x.cl]` (probed: the rebuilt module runs) |
| `save_first_loading_failing_parent_refuses_related_turns` | `(x/xf)`; `(y/yf)`; `/mod y`; `(primitives/add-i64 1 1)` | none of the three code turns prints a value; each refusal names `x.cl`. Rejects 9 | red: 42 |
| `save_first_loading_failing_parent_keeps_saved_file` | `(defn other [] 3)`; exit | `x.cl` holds the saved bytes | not probed |
| `save_first_loading_failing_parent_recovers_on_parent_fix` | a save of `p.cl` repaired; `(x/xf)`; `(y/yf)` | the save prints `[updated: p.cl]` and `[updated: x.cl]`, in that order; then 42 and 42 | red at the first step |
| `save_first_loading_failing_parent_released_by_dropping_reference` | a save of `x.cl` as first written; `(x/xf)`; a save of `p.cl` with a different failing function | `[updated: x.cl]`; 1; the last save prints nothing | not probed |
| `save_directly_importing_held_parent_locks_neg` | a save of `z.cl` that adds an `import` of `p` itself; `(primitives/add-i64 1 2)` | the session is locked and the refusal names `p.cl`. Rejects 8 | not probed |
| `save_first_loading_failing_parent_idle_leg` | the save is made while the REPL is idle; then `(primitives/add-i64 1 2)`; `(x/xf)` | `[errors: x.cl]` before the first value; 3; the second turn is refused | red |
| `save_first_loading_parent_control` | fixture S with P-good; the same save; `(x/xf)` | `[updated: x.cl]`; 42; no diagnostic | green (probed) |

- **The lock's boundary already has a control that passes today:**
  `tests/repl_persist.rs::watch_save_newly_loading_failing_module_names_it_until_its_own_save_compiles`,
  a save that newly imports a failing module that is no parent, locks.
- **"Unrelated" is by module reach**
  ([load drive §7](../../design/int/s127-module-load-drive.md#7-returns-and-handoffs)):
  a turn is related when its module, or a module it asks for, reaches the
  failed rebuild. The fixture keeps `user` unrelated by importing nothing.
  No cell asserts the reach rule's edge where the entry itself imports the
  rebuilt module; the specification says "unrelated" and no more.

### 15.4 A save that retires the active module

| Cell | Session | Requires | Today |
|---|---|---|---|
| `retired_active_module_switches_to_entry_with_warning` | P-good, entry `user`. `/mod p.c`; `(f)`; a save of `p.cl` without `(mod c)`; `(defn here [] 1)`; `(here)` | 42; after the save a warning that names `p.c` and `user`; the next prompt is `user>`; `here` is written to `user.cl`, and `p/c.cl` holds its first bytes. Rejects 10 | red: the prompt stays `p.c>` |
| `retired_active_module_goes_to_named_entry` | The same, started with entry `main` (`main.cl` holds `(defn m [] 6)`) | the warning names `p.c` and `main`; the prompt is `main>`; `(m)` yields 6. Rejects 10 | red |
| `retired_active_descendant_switches_too` | `p.cl` holds `(mod c)`, `p/c.cl` holds `(mod d)`, `p/c/d.cl` holds `(defn g [] 8)`. `/mod p.c.d`; `(g)`; a save of `p.cl` without `(mod c)` | 8; the warning names `p.c.d`; the prompt is `user>` | red |
| `retired_active_module_idle_leg` | The first cell's save made while idle; then `(f)` | the warning precedes the turn's output; the turn runs in `user` and prints no 42 | red |
| `retired_active_module_control` | The first cell with a save that keeps `(mod c)` and adds a definition to `p` | no warning; the prompt stays `p.c>`; `(f)` yields 42 | green |
| `retired_dotted_entry_goes_to_loaded_user` | Entry `a.b`, started as `cranelisp a.b`: `a.cl` holds `(mod b)`, `a/b.cl` holds `(defn bf [] 1)`, `user.cl` holds `(defn u [] 5)`. `/mod user`; `/mod`; a save of `a.cl` without `(mod b)`; `(u)` | a diagnostic that names `a.b` and `user`; the prompt is `user>`; 5. Rejects 10 | red |
| `retired_dotted_entry_loads_file_backed_user` | The same without the two `/mod` turns | the same: 5 | red |
| `retired_dotted_entry_creates_empty_user` | The same with no `user.cl`. After the save: `/list`; `(defn n [] 1)`; `(n)` | the diagnostic; the prompt is `user>`; `/list` shows no definition; 1; `user.cl` then exists and holds `n` once | red |
| `dotted_entry_never_creates_user_otherwise_neg` | Entry `a.b`, no `user.cl`. `/mod user`; `(bf)`; exit | `/mod` reports an unknown module naming `user`; the prompt stays `a.b>`; 1; no `user.cl` exists at exit. Rejects 11 | expected green |
| `retired_dotted_entry_control` | Entry `a.b`; a save of `a.cl` that keeps `(mod b)` | no diagnostic; the prompt stays `a.b>`; `(bf)` yields 1 | green |

- **Already allocated and red:** `removed_declaration_retires_child` and
  `removed_declaration_fails_dependent_until_restored` (§12), for a child
  that is not the active module.
- **Design guard, not spec text:** a `user.cl` that fails to compile at the
  fallback locks the session, names `user.cl` and leaves `user` current
  ([load drive §7](../../design/int/s127-module-load-drive.md#7-returns-and-handoffs)).
  Cell `retired_dotted_entry_failing_user_locks`, same fixture with a
  `user.cl` that does not typecheck. REPL §14.5's triggers do not list this
  load (§10, to `spec`).
- **Not allocated:** what bare `/mod` returns to after the dotted entry is
  retired. [REPL §3.9](../../repl/spec/03-slash-commands.md) sends it to
  the entry module, which no longer exists (§10, to `spec`).
- **`dev`(`src/`)'s module tests** are listed in
  [load drive §7](../../design/int/s127-module-load-drive.md#7-returns-and-handoffs):
  the classification of newly failed modules, the discard set, the reach
  test, the unload operation, the destination choice and the created
  `user`'s registration.

### 15.5 `begin`: the refusal is per form

| Cell | Turns | Requires | Today |
|---|---|---|---|
| `begin_refusal_is_per_form` | P. `(begin (defmacro seven [] (macros/SexpInt 7)) (defn g [] (p.c/f)))`; `(seven)`; `(g)`; `(primitives/add-i64 1 2)` | turn 1 names `p` and does not define `g`; 7; `(g)` is an undefined name; 3; nothing is refused as locked | red: `g` is defined and yields 42 (probed) |
| `begin_refusal_control` | P-good, the same turns | the macro and `g` are defined; 7; 42; 3 | green (probed) |

- **The fixture `design`(int) proposed is not a legal input.**
  `(begin (import [a [x]]) (p.c/f))` puts a module-phase declaration in a
  `begin`, which §5.13.2 makes a compile-time error. The cell above uses a
  macro checkpoint, the one form of a `begin` the specification lets
  outlive a later failure (§9.12.1). Returned to `design`(int) (§10).
- **Not asserted: a definition followed by a failing expression,**
  `(begin (defn h [] 1) (p.c/f))`. Whether `h` stays depends on whether it
  "passed an earlier settle", and the specification does not define a
  settle (§10, to `spec`).
- **Intake: a module-phase declaration inside a `begin` is not reliably
  refused.** Probed at the REPL with nothing failing:
  `(begin (import [b [x]]) (p.c/f))` prints 42 and binds no `x`;
  `(begin (import [b [x]]) 5)` is refused as an
  `illegal redefinition of __expr`; with a `defn` beside it the refusal is
  `undefined variable: import`. Under `--run` the last message is printed
  and the compile fails. §5.13.2 requires a compile-time error in each.
  - **Defect, grade D,** class `silent-accept`: one accepted shape, whose
    harm is a dropped `import` the user meets at the next use; the other
    shapes are refused with a diagnostic that does not state the rule.
  - **Not attributed.** No control separates the reader, the expander and
    the REPL's form dispatch. The line reads
    `// defect: class=silent-accept locus=src/ found=S127 owner=/dev`.
  - Cell `begin_module_phase_declaration_refused_neg`, in
    `tests/spec_05_definitions.rs`: the first shape at the REPL prints a
    diagnostic and no 42; legs for `mod`, `export` and `platform` in the
    place of `import`; one `--run` leg whose compile fails. Control:
    `(begin (defn h [] 1) (defn k [] (h)))`, then `(k)` yields 1. Red today
    on the first shape; the other legs are expected green.

### 15.6 S127-Q4: what an overlap refusal says

Condition 51's cells assert the refusal. These assert its content: the
contested spelling, both canonical declarations, and that their overlap
prevents registration (§8.6.4). All in `tests/s127_overlap_registration.rs`.
No fixture uses the contested spelling in the refused compile, so no
use-site ambiguity is reported in its place (§12, condition 51).

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `overlap_diagnostic_names_spelling_and_both_declarations`, *three modes* | `overlap_unused_pair_refused`'s: `m/f` and the local `f` of `main` (REPL: of `user`) | the diagnostic holds `m/f`, the local declaration's qualified name and the word `overlap` | red: no diagnostic |
| `overlap_diagnostic_names_canonical_not_local` | `s127_overlap_renamed_import_refused`'s: `m/f` and `n/g`, both imported as `h` | holds `h`, `m/f` and `n/g`. Rejects naming the pair by its local spelling alone | red |
| `overlap_diagnostic_names_only_the_overlapping_pair_neg` | Three imports of `f`: `m/f` and `n/f` are `Int -> Int`, `k/f` is `Bool -> Int` | holds `m/f` and `n/f` and does not hold `k/f`. Rejects reuse of the use-site candidate list | red |
| `overlap_diagnostic_origin_legs` | the prelude and an unused local; two traits' methods `render`; a constructor `Mk` and an imported function `Mk` (condition 51's fixtures) | each names its spelling and both declarations as `/sig` prints them: the prelude's by its home module, a method with its trait, a constructor with its type | red |
| `overlap_diagnostic_absent_for_disjoint_pair_control` | `overlap_disjoint_candidates_control`'s | exit status as that control requires; the output does not hold the word `overlap` | green |
| `overlap_diagnostic_repl_later_import` | `overlap_later_import_refused_repl`'s | the refused import's turn holds `m/f` and the qualified name of the local `f`; the next turn evaluates | red |

- **The word `overlap` is this plan's contract for "explains that their
  overlap prevents registration".** The specification leaves the wording
  to the implementation; a cell needs one fixed token to tell this
  diagnostic from §8.6.5's. `dev`(`src/`) writes the message with that word.
  A different token is a one-line change to these cells, agreed with `qa`.
- **Not asserted:** the diagnostic's location, and the order of the two
  names.

### 15.7 Rewrites the suite census found

From §11.5. One rule for `test`: the fixture changes and the subject stays.

| Tests | Change |
|---|---|
| `tests/repl_introspection.rs::s126_own_home_sig_selects_only_local`, `s126_own_home_clif_selects_only_local`, `s126_own_home_clif_refusal_local_line_pastes`, `s126_own_home_clif_refusal_imported_line_pastes`, `s126_own_home_disasm_selects_only_local` | Condition 47's rewritten fixture, as `tests/qualified_self_reference_mc_x3.rs` holds it: `m/f` takes `Bool`, the local `f` takes `Int`. The assertions keep their subject. The imported paste leg asserts a constant of `m/f`'s new body |

- **Not rewritten:** the eight tolerant tests of §11.5.
- **Not `test`'s:** the user-guide sample and the six module tests (§10).

### 15.8 Re-points

| Cells | Line |
|---|---|
| `tests/spec_10_io.rs::s124_1065_prelude_bind_run`, `s124_1065_prelude_bind_link`, `s124_1065_prelude_bind_repl` | `// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 owner=/dev` (§13.8) |
| `tests/search.rs::s127_unreferenced_depth_64_not_end_repl` and the cell after it | `class=input-depth-stack-exhaustion` in place of `class=stack-overflow`; the rest of the line stands ([vocabulary](../AGENTS.md#defect-repro-notation), retired synonyms) |

### 15.9 Completion criteria for `test`

- Every cell of §15.2 to §15.6 exists under its name, with a `// spec:`
  line; the one defect cell of §15.5 carries its line.
- Each red fails on the clause its row names, and `test` reports the
  observed text for each. A cell that is red on its setup is returned, not
  delivered.
- Each control named here passes. A cell this section marks "not probed"
  or "expected green" is reported with what was observed, either way.
- The five rewrites of §15.7 pass today on the new fixture.
- Focused runs only: `s127_module_rules`, `s127_overlap_registration`,
  `spec_05_definitions`, `repl_introspection`, `spec_10_io`, `search`.
- `test` reports a cell it cannot build as specified, with the reason, in
  place of a changed fixture.

### 15.10 Bare `/mod` after the dotted entry is retired

Allocated after the user's ruling of 2026-12-08
([REPL §3.9](../../repl/spec/03-slash-commands.md)): bare `/mod` attempts
the original entry, reports it unavailable and leaves the current module
unchanged. The same ruling makes §15.4's design guard a requirement: a
failing `user.cl` at the fallback locks with `user` current
([REPL §14.5](../../repl/spec/14-file-watching.md)).
`retired_dotted_entry_failing_user_locks` already holds it.

| Cell | Session | Requires | Today |
|---|---|---|---|
| `retired_dotted_entry_bare_mod_reports_entry_unavailable` | `retired_dotted_entry_loads_file_backed_user`'s. After the save: `/mod`; `(u)` | `/mod` prints an unknown-module report naming `a.b`; the prompt stays `user>`; 5, no diagnostic. Rejects a switch to the retired entry, and a silent no-op | red expected: no retirement happens |
| `retired_dotted_entry_bare_mod_returns_after_restore` | The same, then a save of `a.cl` that restores `(mod b)`; `/mod`; `(bf)` | the prompt is `a.b>`; 1 | not probed |

- **Control that passes today:**
  `tests/repl_lifecycle.rs::mod_no_arg_returns_to_entry_module_not_user`.
- In `tests/s127_module_rules.rs`. They ride the next `test` dispatch; no
  wave 1 work depends on them.

### 15.11 Acceptance

**§15 is accepted, with nothing returned.** `test` delivered 49 tests in six
files. `qa` read the cells and observed them in the wave 0 baseline (§16):
33 new reds, each on a clause its row names, the controls green, the five
rewrites green and the five re-pointed guards red as before.

- **The module-phase legs are red on their clause, and the defect is wider
  than §15.5 probed.** §15.5 expected four of the five legs green. Each
  leg puts the declaration before `(p.c/f)`, and all five are accepted:
  `import`, `mod`, `export` and `platform` at the REPL, and `import` under
  `--run`. The shapes §15.5 saw refused have a literal or an
  already-loaded reference after the declaration, and no cell holds them.
- **Attributed to `src/`, by a control.** The same input is accepted once
  and refused the second time in one session:

  ```clojure
  (begin (import [b [x]]) (p.c/f))   ; prints 42, binds no x
  (begin (import [b [x]]) (p.c/f))   ; illegal redefinition of __expr
  ```

  A `begin` whose first member is an unknown call, `(frobnicate 1)`, is
  refused both times. So the declaration is dropped only when a later
  member's reference loads a module in that turn. The reader and the
  expander see the same text in both turns, which excludes them. The
  provisional locus was the blocked-member path of `process_literal_begin`
  in `src/process_form.rs`, a function the wave 3 walk removed; the cells
  turned green with it.
  Grade D stands: the dropped declaration's names are undefined at their
  first use, in either mode. The five cells keep
  `class=silent-accept locus=src/`.
- **`begin_successful_definition_survives_later_refusal` was not
  allocated.** §15.5 left that case out because the specification did not
  decide it. `spec` has since given it as §5.13.2's example, so the cell is
  kept.
- **Three cells pass today and first discriminate when the save route is
  built:** `save_first_loading_failing_parent_keeps_saved_file`,
  `save_first_loading_failing_parent_released_by_dropping_reference` and
  `save_directly_importing_held_parent_locks_neg`.
- **Assertions not yet reached:** the lock of
  `retired_dotted_entry_failing_user_locks`, which fails at the absent
  switch; and every content clause of §15.6 beyond "a diagnostic exists".
  They are first observed when the behaviour is built, and `qa` re-reads
  those cells then.
- **Detection:** `s127_turn_clause_observer_controls` plants wrong values
  and diagnostics in a transcript and shows the per-turn helpers report
  them and ignore the neighbouring turns.

## 16. Wave 0 baseline

**One full run in the repository on 2026-12-08: 9,223 tests, 8,931 passed,
292 failed, 1 skipped, in 307 s. The prediction was 291 to 293 and every
failure traces to the register, to an unbuilt ruling or to one known
document finding. No failure is unexplained.** The tree was `66561a42` with
the uncommitted tests and documents; nothing under `src/` or `crates/`
differed from it.

| | Predicted | Observed |
|---|---|---|
| Cells carrying a defect line, of §8.5's 172 | 169 to 171 | 169 |
| The five module-phase cells (§15.5) | 5 | 5 |
| Reds for unbuilt rulings: §8.5's 89 | 89 | 89 |
| Reds for unbuilt rulings: §15's new cells | 28 | 28 |
| `tests/citation_drift.rs::project_documents_conform_to_the_checked_in_declaration` | not predicted | 1 |
| **Total** | **291 to 293** | **292** |

- **Method.** Each failing test was matched to its source. 174 carry a
  `// defect:` line. The other 118 are the 117 cells of conditions 51, 52,
  53 and 55 and of §15, and the document check.
- **The three carried cells that pass:** 1071's two `--link` cells, which
  pass in some runs (§8.4), and the REPL leg of
  `unit_function_named_like_intrinsic` (§13.2).
- **The document check** fails on the stdlib plan's link to the deleted
  ACT-0961, the finding §10 routes to `dev`(`stdlib/`). §8.5's prediction
  omitted it. It is green once that line is corrected.
- **The register after §15:** 32 defects on 177 cells, and 117 reds for
  rulings that are not built.
- **A regression from here on** is a red that is in neither set.
  [The failing names of this run](s127-census/wave0-baseline-failures.txt)
  are the reference list `qa` compares each wave's run against.

## 17. Wave 1: types row AC-1 and frontend row NL-1

**Wave 1 is adequate for what it built: 18 cells turned green and nothing
regressed. The fallback `review` flagged is not a defect, and probing it
found one that is: the accessor of a private product type is reachable from
outside.** Observed on 2026-12-08 on the uncommitted wave 1 tree: `qa`'s
build, probes, and focused runs of `spec_08_modules`, `s127_nesting_limit`
and `search`; the suite counts are `dev`'s.

### 17.1 The parent-split fallback in `cranelisp-types`

`crates/cranelisp-types/src/resolve.rs::exposed_terminals` and the
own-module arm beside it answer a dotted name `P.member` from the parent
when the direct spelling gives nothing the accessor may see: they take the
public exposures of `P`, and return the key `P.member` from the parent's
home table without reading that key's visibility.

- **Across modules the pair is legal, and the outcome is the specified
  one.** `k` holds `(deftype- P (Mk [:Int v]))` and `(mod c)`; `k.c` holds
  `(export [k [P]])`. From outside, `(k.c/P.Mk 7)` now constructs and
  matches (7). Before wave 1 it was refused, while the same member through
  `(import [k.c [P]])` already worked. Spec §8.7.3 makes a re-export public
  and requires the qualified route wherever the import route works.
- **In one home table the pair could not be built.** Five routes, each
  refused by today's compiler: a dotted binder (`(defn- P.secret …)`); a
  type and a trait of one name; a type and a function of one name; a
  redefinition that changes a type's visibility, with the same structure
  or another; a public constructor spelled like a private type, where the
  fallback keys on the constructor's own terminal and finds no member.
- **`arch`'s reason does not hold as stated.** `deftype-` does not give a
  type and its members one visibility: it registers the canonical accessor
  `P.v` public. That is the reverse pair, and it leaks without the fallback.
- **Classification: a guarded impossibility, graded by probe.** It is
  asserted with a falsifier, not measured: any registration that gives a
  member key a visibility other than its type's refutes it.

**Defect, grade C, `cranelisp-typecheck` (focus):** the canonical accessor
of a private product type is public. With `m` holding
`(deftype- P [:Int v])` and `(defn give [] (P 5))`, an unrelated module's
`(m/P.v (m/give))` yields 5 under `--run` and at the REPL. It predates
wave 1: the `66561a42` binary does the same.

- **Mechanism, by observation:** the table records `P` and the bare alias
  `v` private and `P.v` public; the constructor of a private sum type is
  private and is refused from outside (the control). The registration
  passes a literal `Visibility::Public` at
  `crates/cranelisp-typecheck/src/adt.rs::synthesise_one_accessor`.
- **Harm:** a private type's fields are read from any module that is handed
  a value of it. No memory fault.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `private_product_accessor_not_reachable_from_outside_neg`, *three modes* | the fixture above | refused, naming `P.v` as private to `m`; no 5 and exit status not 5. Controls: `deftype` in place of `deftype-` yields 5; a child `m.c` making the same call yields 5 | red: 5 |
| `reexported_private_type_member_through_exporter` | `k` and `k.c` above; `(match (k.c/P.Mk 7) [(k.c/P.Mk v) v])` from outside | 7, no diagnostic. Control: `P` public in `k` | green from wave 1 |
| `private_import_is_not_an_exposure_neg` | the same with `k.c` holding `(import [k [P]])` and no export | refused; no 7. Rejects a fallback that reads private exposures of the parent | green |
| `public_value_spelled_like_private_type_exposes_no_member_neg` | `m` holds `(deftype- P (Mk [:Int v]))` and `(deftype T (P [:Bool w]))`; `(m/P.Mk 7)` from outside | refused, naming `P.Mk` as private. Rejects a fallback keyed on the parent's spelling | green |

- In `tests/spec_08_modules.rs`. The first cell carries
  `// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/adt.rs::synthesise_one_accessor found=S127 owner=/dev`.
- **`dev`(typecheck)'s module test, with the fix:** every key `deftype` and
  `deftype-` register for a type carries the type's visibility. That test
  is the measurement the classification above lacks.
- **`dev`(types)'s module test:** the fallback over a planted table with a
  public `P` and a private `P.member` in one home, stating what it returns,
  so the behaviour is recorded where the impossibility is guarded.

### 17.2 Adequacy

| Surface | Green from wave 1 | Suite, per `dev` | New failures |
|---|---|---|---|
| `cranelisp-types`, row AC-1 | 8: the two private-submodule refusals, the two short member names from the subtree, three re-export members, the qualified reference through an exporter | 285 failed | none in the binaries `qa` ran |
| `cranelisp-frontend`, row NL-1 | 10: both far-beyond cells, five shapes at `4 × N`, the over-limit imported file, the 3,000-element flat list, the 512-level unreferenced file | 275 failed | one, expected |

- **The arithmetic closes:** 292 at §16, less 18, plus one is 275. `qa`
  compared `dev`'s failing names with §16's list.
- **The one new failure is the public-API check,**
  `tests/public_api_relocations.rs::public_api_check_runs_against_every_baselined_crate`.
  Wave 1 changed approved public API and the baselines are regenerated at
  the phase checkpoint, so it stays red until then. It is no regression,
  and it is in neither set of §16; `sprint` holds it for `arch`'s diff.
- **Condition 53's limit, location and message clauses have now executed**
  for written nesting: the ten green cells pass on them. Residual 2 of §14
  remains for expanded code and for the boundary.
- **Still red in these two conditions, and why:**
  - the boundary cells and the within-limit shapes end the process below
    the limit: 1067 and the binary's compile thread, wave 2 and typecheck;
  - nesting produced by expansion is bounded by the binary's walks, wave 2;
  - `s127_dotted_reexport_inside_qualified_constructor` and its trait-method
    sibling need typecheck's parent split after rule 5.
- **Annotations re-marked:** the four rows of the modules chapter that
  cited these cells (the private-submodule rule, the re-exported dotted
  member, and §8.7.3's subtree and re-export rules) and appendix C §C.7.

### 17.3 `nesting_limit_expanded_code*`: re-fixtured

`dev`(frontend) is right. The fixture chains `N + 16` macros that each add
one level, so the expander's iteration limit of 100 (spec §9.3.3) fires
before any nesting is measured, and the 100-level controls sit on that
limit too. The subject is unchanged: shallow macros whose composition nests
past `N`.

- **New fixture:** each macro's template adds 8 levels. 66 macros give 528
  levels in 66 iterations; the within controls use 12 macros, 96 levels.
  The shallow controls stay at 4 levels.
- **Probed:** 4 macros of 8 levels compile to 42. A single template of 16
  levels ends the process on stack exhaustion, as does a 90-level chain;
  both are within the limit and are 1067's face. So the re-fixtured cells
  stay red until the binary's walk and 1067 land, and are then red or green
  on the nesting clause.
- **Not asserted:** which limit reports a program that exceeds both.
- To `test` with §15.10's cells and §17.1's.

### 17.4 Fixtures at the limit and the test thread

A test thread in a debug build cannot recurse over a structure `N` levels
deep. Cells at or near the limit build their source as text, iteratively,
and hand it to the compiler process; they do not parse, print or walk it in
the test process. A module test that needs an `N`-level value builds it by
iteration and runs on a thread with an explicit stack size.

## 18. Wave 2 entry: `dev`(typecheck)

**`test`'s delivery of §17.1, §17.3 and §15.10 is accepted, with nothing
returned.** Read from its sources and its log of the three touched binaries
(445 tests, 104 failed) on 2026-12-08; `qa` ran nothing, as `docs` held the
test lock.

- **Five new reds, each on its clause:** the private accessor in three
  modes (yields 5, no diagnostic) and the two bare-`/mod` cells. Every
  other failure in the log is in wave 1's list, and no cell of that list
  in these binaries turned green.
- **The four re-fixtured expansion cells are red on stack exhaustion,** the
  528-level pair and the 96-level controls alike. Their nesting clauses
  are still unobserved (§17.3).
- **`retired_dotted_entry_bare_mod_returns_after_restore` does not yet
  discriminate.** Its own clauses pass today because the session never
  leaves `a.b`; it is red on the retirement clauses it shares.
- **The refusal helper's home check is loose:** it requires the word
  `private` and the module name `m`, a single letter. Accepted, because
  the member name and the absent value carry the cell.

**Cells this change-set must turn green: eight.**

| Work | Cells |
|---|---|
| The private accessor (§17.1) | `tests/spec_08_modules.rs::private_product_accessor_not_reachable_from_outside_neg`, `private_product_accessor_not_reachable_from_outside_neg_link`, `private_product_accessor_not_reachable_from_outside_neg_repl` |
| Row AC-1's own-module arm; ACT-1123's inside face | `tests/spec_08_modules.rs::s127_dotted_reexport_inside_qualified_constructor`, `s127_dotted_reexport_inside_qualified_trait_method` |
| T-MSIG | `tests/s127_overlap_registration.rs::overlap_any_constituent_disjoint_control_bool_pair`, `overlap_any_constituent_disjoint_control_int_pair`, `s127_multi_signature_candidates_select_by_any_clause` |

- **Must stay green:** `private_product_accessor_access_controls`,
  `reexported_private_type_member_through_exporter`,
  `private_import_is_not_an_exposure_neg` and
  `public_value_spelled_like_private_type_exposes_no_member_neg`.
- **No solution cell turns for row OV-1 in this change-set.** Condition 51
  goes green when the binary calls the predicate. `dev` evidences
  `check_exposure_overlap` and the constituent projection by module tests
  over §11.3's planted pairs, both legs, and the visibility test of §17.1.
  ACT-1122 has no solution cell.
- **Reference list:**
  [280 failing names](s127-census/wave2-entry-failures.txt), wave 1's 275
  and the five above. The expected result is 272, with those eight gone
  and nothing added. The public-API check is on the list and stays red
  until the checkpoint. 1071's two `--link` cells may add up to two.
- **A failing name outside the list is a regression** and stops the
  change-set.

## 19. Wave 2 adequacy and wave 3 entry

**Wave 2 is adequate: the eight entry cells are green, nothing else moved,
and `dev`'s full run is the expected 272.** `qa` ran `spec_08_modules` and
`s127_overlap_registration` on the uncommitted tree on 2026-12-08: the
eight are gone from the failing names and none is added. The suite count is
`dev`'s. Four annotation rows of the modules chapter are re-marked.

- **Not evidenced at this layer:** `check_exposure_overlap` has no caller,
  so no compile refuses an overlap yet; it stands on its module tests.
  `review`'s finding (trait dispatch skipped when a family drops out late)
  is held by `dev`'s module test, which `qa` did not run.

### 19.1 A family callee whose argument triggers settlement

`design`(typecheck)'s falsifier for "a sole family survivor waits for its
call" ([use-site selection §5.2](../../design/typecheck/use-site-candidate-selection.md#52-application-constraints-including-auto-curry)).
Fixture: `m` holds `(defn f ([:Int x] 11) ([:Int x :Int y] 12))`; `n` holds
`(defn f [:Bool x] 13)`; `a` holds `(defn g [:Int x] x)` and `b` holds
`(defn g [:Bool x] 0)`. `main` imports `g` from both. In
`tests/s127_overlap_registration.rs`, `--run` and REPL.

| Cell | `main` | Requires | Today |
|---|---|---|---|
| `family_callee_with_settling_argument` | imports `m/f` only; `(f (g 2))` | 11, no diagnostic | green (probed) |
| `contested_family_callee_with_settling_argument` | imports `m/f` and `n/f`; `(f (g 2))`; `(f (g 2) (g 3))`; `(f (lt-i64 (g 2) 3))` | 11; 12; 13. Rejects a replay made before the call is attached, which finds no pending site | green (probed) |
| `contested_family_callee_with_match_argument` | the same imports; the argument is a `match` over `(g 2)` that yields an `Int` | 11 | not probed |
| `family_callee_uncontested_argument_control` | the same imports; `(f 2)` | 11 | green (probed) |

- These pass today and are fences for the deferral. A value cell asserts
  no diagnostic; the required values are not 1.
- **Not built by `qa`:** the case as `design` words it, a family that is a
  contested spelling's only *value* candidate. `test` states the fixture it
  used for that leg, or returns it.

### 19.2 Overlap at a cluster's end

For the caller `dev`(typecheck) deferred to wave 3
([typecheck §5.3](../../design/typecheck/typecheck.md#53-overlap-at-registration-row-ov-1)).

- **A local definition and a prelude name** is already allocated and red:
  `overlap_origin_prelude_local` and the `def_over_prelude_*` cells
  (condition 51, §11.1).
- **Two siblings of one cluster** has one red cell, `overlap_origin_two_traits`.
  Added, in `tests/s127_overlap_registration.rs`:

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `overlap_cluster_siblings_refused`, *three modes; REPL as one `begin`* | one module holds `(deftype Box [:Int v])` and `(defn v [x] 99)`; nothing uses `v` | refused, naming `v` and both declarations (§15.6's contract); the location is on a line of one of the two. Control: the function named `w` yields its value | red expected: both register |
| `overlap_cluster_siblings_either_order` | the same with the `defn` first | the same refusal. Rejects a check made only as the later declaration registers | red expected |

- **The comparison changes nothing it reads.** `dev`(typecheck)'s module
  test, with the caller: the fresh-identifier counter and the substitution
  are equal before and after the cluster-end comparison, for a cluster with
  a kept pair and for one with a refused pair. Diagnostic observer for
  `test`, `overlap_comparison_leaves_schemes_unchanged`: at the REPL a
  module holding a disjoint same-spelling pair and `(defn id2 [x] x)`
  prints the same `/sig id2` as the module without the pair.

### 19.3 Wave 3 entry: `dev`(`src/`)

**Before it starts:** `docs` has changed the traits guide sample, and the
six module tests of §11.5 are re-fixtured in this change-set.

**Cells to turn green: 139,** of the
[reference names](s127-census/wave3-entry-failures.txt): 272 at entry, 278
with §19.2's six.

| Work | Cells | Count |
|---|---|---|
| Conditions 48 and 51, and the S127-Q4 content | untagged reds of `s127_overlap_registration` (29), `spec_08_name_shadowing` (13), `repl_introspection` (4), `spec_05_definitions` (2) and two of `spec_08_modules`; `src/imports.rs::install_exports` (11) and `collect_name` (2) | 63 |
| Condition 52 with §15.2 to §15.4 and §15.10; D3 and the access rule's binary side | untagged reds of `s127_module_rules` (42) and `fq_ref_autoloads_absolute_module_path`; `check_private_submodule_import` (10) | 53 |
| Row NL-1's compile thread and the binary's walks | untagged reds of `s127_nesting_limit` (7); the unreferenced 64-level file (1) | 8 |
| The mount defect, 1104, the generated `defmacro` diagnostic, the module-phase `begin` | `handle_import` (6), `src/bootstrap.rs` (3), `macro_clause.rs` (1), `locus=src/` `silent-accept` (5) | 15 |

- **Expected result: 133 failing names, and no name outside the list.**
  123 if the ten cells tagged 1067 also turn, which
  `design`(int)'s 64 MiB compile thread predicts; they are expected and not
  required. The public-API check stays red; the document check follows the
  open findings.
- **The cluster-end caller belongs to wave 3, as a `dev`(typecheck)
  change-set after `dev`(`src/`)'s and before the wave's closing run.**
  Condition 51's cells whose pair holds a local definition turn only with
  it; the installer turns the import-only pairs. The 139 and the 133 are
  the wave's closing numbers, after both change-sets and §19.2's cells.
  `dev`(`src/`)'s own run is compared for one thing: no failing name
  outside the list.
- **Assertions first reached in this wave,** which `qa` re-reads at its
  close (§15.11, §17.3): the overlap diagnostic's content, the fallback
  lock, the bare-`/mod` restore leg, and the expanded-code nesting clauses.

### 19.4 Acceptance of `test`'s §19.1 and §19.2 delivery

**Accepted from the log and the sources on 2026-12-08; `qa` ran nothing.**
24 cells in `tests/s127_overlap_registration.rs`: 71 run, 36 passed, 35
failed, the 29 reference names and the six new sibling cells.

- **The fences are green,** including the `match` argument and the
  sole-value leg, `family_callee_only_value_candidate`: family `m/f` beside
  trait `n/F` imported as `f`.
- **The six sibling cells fail on their clauses:** no refusal, no
  `overlap`, neither declaration named, no location; the renamed control
  yields 99 in three modes.
- **The reference list is now 278 names.** The closing expectation stays
  133: the six turn with the cluster-end caller.
- **Held open:** `overlap_comparison_leaves_schemes_unchanged` is green
  with no caller in source, so it cannot show the comparison ran. The
  property stands on `dev`(typecheck)'s module test with the caller. The
  sibling cells' continuation after the refusal is unreached until then.

### 19.5 Wave 3 pass 1: failures outside the reference list

From `dev`(`src/`)'s pass 1 log and the sources on 2026-12-08; `qa` ran
nothing. 254 failed, 61 reference cells green, 37 outside the list.

| Group | Tests | Classification | Route |
|---|---|---|---|
| 1 | 27 | The stdlib `testing` module loads `runner`, whose `discover-tests` the batch gate refuses | With the user. Not classified here |
| 2 | 4 | Fixture: each builds a dotted module whose parent has no source or no `mod` for it, which spec §8.1.1 now refuses. The compiler's refusal is the specified one and names §8.1.1 | `test`, below |
| 3 | 2 | Fixture: each requires the word `ambiguous` for a pair the installer now refuses as an overlap (spec §8.6.4, S127-Q4). §11.5's prediction that they stay green was wrong | `test`, below; `design`(typecheck) |

- **Why §11.5 was wrong.** It relied on typecheck §5.3: a bare ambiguous
  use is reported as the ambiguity. The installer refuses before any use
  is inferred, so an imported or prelude pair never reaches that report.
  The six other tolerant tests stayed green.
- **To `design`(typecheck):** §5.3's "no diagnostic precedence is pinned"
  no longer describes the import-side asker. State the precedence for the
  cluster-end asker before `dev`(typecheck) builds it. Spec §8.6.4 says the
  refusal does not wait for a use.

**Rewrites for `test`.** Each keeps its name and its second assertion.

| Test | Change |
|---|---|
| `spec_08_modules::qualified_name_to_undeclared_registered_child_resolves_to_root_module` | The two subject legs drop `b`'s import of `a.q`; `a/q.cl` stays on disk, undeclared. Requires 9 and 99 as now. The controls keep the import. The premise "another module loaded the undeclared child" is no longer constructible; `undeclared_child_not_accessible_neg` holds that refusal |
| `platform_errors::platform_nested_non_entry_declaration_rejected_neg`, `s124_0973_nested_link`, `s124_0973_nested_repl` | The fixture gains `nested.cl` holding `(mod helper)`, so the platform clause of spec §10.9.1 is reached. Assertions unchanged |
| `spec_08_prelude_outer_scope::explicit_import_over_prelude_neg_emits_ambiguity`, `super_import_wrapper_collides_when_prelude_globs_primitive_neg` | Require §15.6's contract: exit 1, the word `overlap`, the spelling and both declarations (`libc/gulp` and `prelude/gulp`; `bits/bit-and` and `primitives/bit-and`). Cite §8.6.4. Keep "does not run to 105" and "to 8" |

**Added from pass 2 (§19.6), for the same dispatch.**

| Test | Change |
|---|---|
| `cli_missing_entry::dotted_empty_entry_persists_at_mapped_path` | The fixture gains `core.cl` holding `(mod str)`; assertions unchanged. If the parent is refused for its missing child file before the entry is created, return the cell to `qa`: that is a question between REPL §0.5.6 and §8.1.1, not a fixture matter |
| new `dotted_empty_entry_without_parent_refused_neg` | Today's fixture, no `core.cl`. Requires a diagnostic naming `core` and §8.1.1's reason, no file at `core/str.cl` or `core.str.cl`, and no value for the definition |
| the user-sample harness, for a `/search` sample | Repeat the query while the output ends with the `indexing N module(s)` note, to a stated bound, and compare the last output. A sample whose expected text holds that note is compared at once |

- **Defect lines naming removed functions,** in `tests/s127_module_rules.rs`,
  `tests/spec_08_modules.rs` and `tests/search.rs`: `collect_name`,
  `check_private_submodule_import`, `enrol_declared_submodule`. For a cell
  now green, add `fixed=S127` and the note that the fix deleted the locus.
  For a cell still red, `dev`(`src/`) names the live locus at pass 2.

### 19.6 Wave 3 pass 2: attribution

From `dev`(`src/`)'s run 4 log and the sources on 2026-12-08: 206 failed,
113 reference cells green. `qa` ran `user_samples` only.

| Item | Classification | Route |
|---|---|---|
| `helper_save_dropping_its_prelude_opt_out_is_refused_as_a_cycle` (`src/` module test) | Design gap. The build does what int load-drive §2.3 and spec §8.5.4 edge 5 say: a refused code turn leaves nothing. The test models a restart as two code turns, which S127-Q3 changed. No spec text requires the save route to end as two code turns do | `design`(int) restates int §6.12's restart parity against a real startup, or withdraws it; then `dev`(`src/`) re-fixtures |
| `samples_cli_reference` | Load-sensitive, unconfirmed cause. The output carries the specified partial-result note. It passed three times alone and in a whole-binary run (22 of 22); it failed only in the full runs 3 and 4 | `test`, §19.5. `dev`(`src/`) on the falsifier below |
| `dotted_empty_entry_persists_at_mapped_path` | Fixture: a dotted entry with no parent source, which §8.1.1 refuses | `test`, §19.5 |
| `begin_successful_definition_survives_later_refusal` | Nonconforming build. Spec §5.13.2 gives this fixture as its example and §8.5.4 edge 5 says a refused expression does not undo a published cluster. No spec question | `design`(int): where the cluster publishes relative to a later expression's load; then `dev`(`src/`) |
| Six `s127_mount_*` | Defect, changed symptom. Wave 0: a prompt refusal. Now `--run` reaches the 30 s bound and the REPL reports a retry limit of 100 on `cs`. The qualified controls pass | `dev`(`src/`). Class is now non-termination; `test` re-tags when the locus is named |
| `nesting_limit_boundary_repl`, `s127_nesting_macro_result_200000` | Unbuilt: the same `stack exhausted` as wave 0. The `--run` and `--link` boundary cells and the three other macro-result cells are green | `dev`(`src/`): the REPL's compile path and the rejected-expansion path are off the 64 MiB thread or walk recursively |

- **The sample's falsifier.** The index worker now calls the installer
  with the overlap comparison. If the index pass is slower for it, the
  sample is the first to show it. Measure the time from start to an empty
  indexing note on the stdlib, before and after wave 3. Equal times make
  it suite load alone.
- **The standing difference the first row leaves.** After the closing
  save, the session holds `x` compiled; a fresh session importing `x` is
  refused. Which cycle member is refused depends on the entry side
  (int §6.11), and that predates this sprint.
- **Observation, not allocated.** The refused dotted entry is reported as
  file `str.cl` with "save a version that compiles", and no save of that
  file can clear it. `design`(int) decides whether the lock names the
  missing parent.

### 19.7 Evidence delta for `test`: wave 3 review fixes and the `begin` split

One dispatch. Cells go in `tests/s127_module_rules.rs` unless a row says
otherwise. `p` failing means `p.cl` fails to typecheck; `p` declares `c`
and `p/c.cl` holds `(defn f [] 5)`. None is probed: a review holds the
tree. Each cell states the clause it failed on, or that it is green.

**Review fixes** (load-drive design §2.2, the two closed breaches, and §6.1).

| Cell | Fixture | Requires |
|---|---|---|
| `cached_writer_with_child_trait_home_restores_once` | `p` declares `(mod traits)`; `p/traits.cl` holds a trait; `p` implements it for `Int`; `main` imports `p` and calls the method. Run twice | both runs yield the value with no diagnostic; the warm run's module trace shows one restore of `p`. Control: the same with the trait in a root module `t` |
| `cached_trait_home_undeclared_on_warm_run_neg` | a writer `w` implements a trait of `h.traits`; `h` declares it. Run once; then `h.cl` loses `(mod traits)` | the second run is refused, naming `h` and §8.1.1's reason, and yields no value. Rejects a cache hit that installs the home before its parent. Control: an untouched warm run yields the value |
| `refused_dotted_entry_save_stays_refused` | REPL on `text.str`, no `text.cl`; then the entry's own file is saved with compiling source | the save reports errors naming `text`, never `[updated:`; an expression is still refused. Then `text.cl` with `(mod str)` is created: the lock clears and the entry's function is callable |
| `refused_child_save_stays_refused` | REPL on `user`; `x.cl` lacks `(mod y)`; `/mod x.y`, then a compiling save of `x/y.cl` | `/mod` is refused naming `x`; the save is refused the same way and clears nothing. A save of `x.cl` adding `(mod y)` then makes `/mod x.y` succeed |
| `type_command_on_deep_nesting`, in `tests/s127_nesting_limit.rs` | `/type` on an expression at the limit, one level beyond, and 100 times beyond | at the limit, the type; beyond, §C.7's located refusal and never `stack exhausted`; a following expression evaluates each time |

**The `begin` split** (load-drive design §2.3, *A `begin` is refused per
form*; spec §5.13.2, §8.5.4 edge 5, §9.3.4, §9.6.1, §9.12.1).

| Cell | Input | Requires |
|---|---|---|
| `begin_four_members_expression_refused` | `(begin (defmacro seven [] …) (defn h [] 1) (seven) (p.c/f))`, `p` failing | the refusal names `p`; `(seven)` yields 7 and `(h)` yields 1 afterwards; the session is unlocked. Control: `p` compiling, the `begin` yields 5 |
| `begin_four_members_definition_refused` | the same with `(defn g [] (p.c/f))` last | `(seven)` yields 7; `h` and `g` are both undefined. Rejects a cluster published in part |
| `begin_generated_macro_not_visible_before_its_position` | `make-m` is a macro writing `(defmacro m [] …)`; `(begin (primitives/add-i64 (m) 1) (make-m))` | member 0 fails on `m` as an ordinary unresolved name; `m` is not expanded there. Control: `(begin (make-m) (primitives/add-i64 (m) 1))` yields the value |
| `begin_generated_definition_keeps_redefinition_refusal` | a macro `mk` writing `(defn k [] 1)`; `(begin (mk) (defn k [] 2))` | refused as §9.6.1's redefinition of a generated definition; `k` is not 2. Control: `(begin (mk))`, then `(k)` yields 1 |
| `begin_generated_definition_saved_as_the_call` | `(begin (mk) (defn other [] 3))` in a file-backed session | the saved file holds `(mk)` and `other`, and no `(defn k`; a restart yields 1 for `(k)` |
| `begin_expression_only_members` | `(begin 1 (primitives/add-i64 1 2))`; and `(begin 1 (p.c/f) 9)`, `p` failing | 3; then the refusal naming `p`, no value 9, and an unlocked session |
| `begin_macro_call_member_refused` | `(begin (defn h [] 1) (wrap))`, where `wrap` expands to `(p.c/f)`, `p` failing | the refusal names `p`; `(h)` yields 1. Twin: `wrap` expanding to `(defn g [] (p.c/f))` leaves `h` undefined |

**Load discovery and macro output** (load-drive design §2.3, steps 2 and
3; the wave 3 review's four findings). `p/c.cl` also holds
`(deftype T [:Int v])`; `q` is a compiling module holding the macros named.

| Cell | Input | Requires |
|---|---|---|
| `begin_annotation_load_refused_before_later_definition` | `(begin (defn h [] 1) :p.c/T 1 (defn g [] 2))`, `p` failing | the refusal names `p`; `(h)` yields 1; `g` is undefined; the session is unlocked. Control, `p` compiling: the expression fails as a type mismatch that does not name `p`, and `(h)` and `(g)` both yield |
| `begin_generated_definition_load_refused_refuses_cluster` | `(begin (defn h [] 1) (make-g))`, `make-g` expanding to `(defn g [] (p.c/f))`, `p` failing | `h` and `g` are both undefined. This is `begin_macro_call_member_refused`'s twin, kept as its own cell. Control, `p` compiling: `(g)` yields 5 |
| `begin_generated_output_expands_once` | the control above, with `make-g` observable when it runs | one expansion across the load gap. If no e2e observer exists, say so: the property is then `dev`(`src/`)'s module test |
| `begin_kept_prefix_keeps_macro_dependency` | `(begin (q/make h) (p.c/f))`, `q/make` writing `(defn h [] 1)`, `p` failing; then a save of `q.cl` changing what `make` writes | `(h)` yields 1 after the refusal. The save's notices equal those of the control session, whose last member compiles. Rejects a kept definition published without its macro edge |
| `checkpoint_dependency_survives_later_refusal` | one top-level macro call, outside a `begin`, whose output is a `defmacro m2` that uses `q` and then a definition whose parameter type names a module under a failing parent | the refusal names the failing parent; `(m2)` still expands and yields; a save of `q.cl` still prints its notice. Control: no failing parent, the definition is callable |

**Reports and `/mod`.**

| Cell | Fixture | Requires |
|---|---|---|
| `undeclared_entry_report_names_the_parent` | REPL on `text.str`, no `text.cl` | the errors notice names `text`; the lock's refusal asks for `text.cl` and never for a compiling `str.cl` |
| `undeclared_entry_report_names_the_declaring_file` | `text.cl` present without `(mod str)` | the refusal names `text.cl` and the declaration to add; its save adding `(mod str)` releases the lock. Control: declared from the start, no notice |
| `mod_with_only_an_ancestor_failed_leaves_active_module` | `/mod p.c`, `p` failing | the session locks naming `p.cl`, and the prompt stays in `user` (REPL §3.9). The target is unloaded with the parent's subtree: a save of the child's file prints nothing. Control: `p` compiling, the prompt is `p.c` |

- **The last cell agrees with the design** as `design`(int) revised it on
  2026-12-08: no switch, and the target unloaded.
- **Already held, not repeated:** `begin_refusal_is_per_form`,
  `begin_successful_definition_survives_later_refusal` and their control.

### 19.8 Wave 3 close position

From run 8's log on 2026-12-08: 9,337 run, 187 failed. `qa` ran nothing.

- **Turned: 120 of the 278 reference names,** every cell §19.3 gave
  `dev`(`src/`) except the ones below, and the ten tagged 1067.
- **Still red on the list: 158,** in
  [the close list](s127-census/wave3-close-failures.txt).

| Owner | Cells | Count |
|---|---|---|
| `dev`(typecheck), wave 3: the cluster-end caller | condition 51's pairs holding a local definition, in `s127_overlap_registration` (20, with §19.2's six), `spec_08_name_shadowing` (12), `spec_05_definitions` (2), `spec_08_modules` (2) | 36 |
| `dev`(typecheck), wave 4 | `s127_impl_fixed` (10), the defects located in `cranelisp-typecheck` (95) and the one scheme-publication display cell | 106 |
| `dev`(backend), `dev`(platform) | `compile_direct_call` (4), `compile_extern_call` (5), `dec_rc` (5) | 14 |
| checkpoint and document owners | the public-API check; the document check | 2 |

- **Outside the list: 29.** 27 carry group 1's signature. Two,
  `exemplar_web_server_serves_form_solution_and_not_found_over_http` and
  `exemplar_web_server_fans_out_concurrent_requests_overlap`, show only a
  server that exited before listening; their linked sibling carries the
  signature. Unverified as group 1.
- **Expected at wave 3's close, excluding those 29: 122,** after the
  cluster-end caller turns its 36. §19.7's cells are outside that number;
  each red among them adds one, with its owner.
- **Not yet re-read by `qa`:** the assertions first reached in this wave
  (§19.3). That is the close's adequacy step, after the review.

### 19.9 After the cluster-end caller: three attributions

From the coordinator's account of the run on 2026-12-08 (9,344 run, 156
failed) and the sources. `qa` ran nothing. For `test`, with §19.7, one
dispatch.

| Item | Decision | Route |
|---|---|---|
| `overlap_cluster_siblings_refused_repl`, `overlap_cluster_siblings_either_order_repl` | Cell expectation, and `qa`'s: §19.2 asked for a line. REPL §5.1 admits "file/line/column or character span", and the REPL prints a span for every type error. Not a renderer defect | `test`, below |
| `s126_definition_export_private_conflict_run_refused` and `_repl_refused` | Fixture. `(defn- f [] 11)` beside an export of `m/f : (Fn [] Int)` breaks two rules of §8.6.4 at once, and both require rejection. The spec orders neither diagnostic, and no cell pins one. No ruling is needed | `test`, below |
| `src/code_facts/tests.rs::an_imported_bare_name_selects_the_body_it_names` | Fixture: an import and a definition of one spelling and one type, which §8.6.4 refuses | `dev`(`src/`), in its current pass: give the definition a type that does not overlap |

**Changes for `test`.**

| Test | Change |
|---|---|
| the two REPL sibling cells | The location clause, in the REPL leg only: the diagnostic carries a span that is not `0..0` and lies inside one of the two declarations of the input. Batch legs keep the line |
| the two private-conflict cells | The private definition becomes `(defn- f [:primitives/Int x] 11)`, which does not overlap `m/f`. Assertions unchanged, so the definition/export restriction alone decides |
| `s127_module_rules::mod_child_with_failing_parent_locks` | It expects the earlier switch. After `/mod p.c` with `p` failing: the lock names `p.cl`, the prompt stays `user`, and `(f)` is refused. After the repairing save: `(f)` in `user` is an undefined name, never 42. Then `/mod p.c` again and `(f)`: 42, once, with the prompt `p.c` (REPL §3.9, §14.5, §14.6) |
| new `s127_definition_export_overlapping_pair_refused`, `--run` and REPL | Today's fixture. Requires a refusal and no value 23. The wording is not asserted |

**Walk order and depth** (load-drive design §2.3 as rewritten on
2026-12-08, *The walk*, *Waiting is in place*, *A refusal*). In
`tests/s127_module_rules.rs`, with §19.7's fixtures; none probed.

| Cell | Input | Requires |
|---|---|---|
| `begin_later_checkpoint_not_published_after_refused_annotation` | `(begin :p.c/T 1 (defmacro later [] …))`, `p` failing | the refusal names `p`; `(later)` afterwards is an unresolved name. Control, `p` compiling: the expression fails as a type mismatch and `(later)` expands |
| `begin_nested_generated_definition_refuses_cluster` | `(begin (defn h [] 1) (make-g))`; `make-g` emits `(inner)`, which emits `(defn g [] (p.c/f))`; `p` failing | `h` and `g` are both undefined. Control, `p` compiling: `(g)` yields 5 and `inner` ran once, by the observer of `begin_generated_output_expands_once` or not at all |
| `begin_double_gap_keeps_all_output` | one member, a call emitting `(r1/mk-a)`, `(defn mid [] 2)` and `(r2/mk-b)`; `r1` and `r2` are unloaded compiling modules whose macros each emit a definition | `(a)`, `(mid)` and `(b)` all yield. Rejects a second gap that restarts from the first and loses output |
| `begin_refused_emitted_expression_refuses_its_member_whole` | `(begin (defn h [] 1) (both))`, `both` emitting `(defn a [] 1)` and then `(p.c/f)`; `p` failing | `(h)` yields 1 and `a` is undefined: the member is refused whole and the earlier member's cluster publishes |

- **§19.7's `begin` cells agree with the rewritten rule;** each was read
  against it and none changes. The last row here is `qa`'s addition: the
  rule states it and no listed cell separates it from the definition rule.
- **The design allows resumption at depth to be carried.** If it is, the
  second and third cells stay red with `dev`(`src/`) as owner, and the
  carry needs the user's acceptance as a residual.

### 19.10 Acceptance of §19.7 and §19.9, and the batch for `dev`(`src/`)

**Accepted from `test`'s log and the sources on 2026-12-08:** 255 run, 251
green. `qa` probed the nesting boundary with the built binary and ran no
test.

**The four reds.**

| Cell | Decision | Route |
|---|---|---|
| `refused_dotted_entry_save_stays_refused` | Wrong expectation, `qa`'s. Creating a file triggers nothing (REPL §14.1), and load-drive design §2.1 gives the remedy as "create the ancestor's file, then save this file". The cell created the parent and saved nothing | `test`, below |
| `undeclared_entry_report_names_the_parent` | Wrong expectation. The output is the designed one: the notice names the entry's own file, its diagnostic names `text`, and the lock asks for the parent's file and a save of this one. It never asks for a version that compiles | `test`, below |
| `refused_child_save_stays_refused` | Design question. The build treats `/mod` onto an undeclared child as REPL §3.9's unknown module: reported, no lock, nothing registered, so no later report. Load-drive design §2.1 says the `/mod` route records the refusal, which would lock. `test` is right that the cell assumed the second | `design`(int) states which; the cell follows. The closed breach itself is held by the entry cell's green clause, "own save reports the same parent error without update" |
| `type_command_on_deep_nesting` | The cell is wrong and it found a defect elsewhere. `/type` agrees with evaluation at 511, 512 and 513 (probed). But 512 nested applications are refused and 511 compile, in the REPL and under a `defn` in `--run`. Frontend design §4 and row NL-1 both say 512 is the deepest that compiles. Appendix C leaves the number to the implementation, so no spec clause is broken | `test`, below. Intake: `class=wrong-reject`, provisional locus `crates/cranelisp-frontend/src/nesting.rs`, owner `dev`(frontend), unless `arch` restates the row as 511 |

- **Why the boundary cells missed it.** `nesting_limit_boundary` accepts a
  boundary anywhere from eight below the limit to one above.

**Expanded once: accepted on `dev`'s module tests,** on one condition. No
e2e observer exists. `dev`(`src/`) states that
`a_gap_inside_a_calls_output_resumes_the_output` and
`a_gap_at_depth_invokes_each_held_call_once` fail when a second
invocation is planted. Until then the clause is asserted, not measured.
The review's gap in the module tests, output produced between two gaps,
is held e2e by `begin_double_gap_keeps_all_output`, whose `mid` lies
between them.

**Generated redefinition: the fixture changes.** `test` is right. The cell
stays as a fence and a discriminating cell is added below.

**For `test`, one dispatch.**

| Cell | Change or fixture | Requires |
|---|---|---|
| `refused_dotted_entry_save_stays_refused` | after creating the parent's file, save the entry's own file again | that save clears the lock and `(s)` yields 3. Before it, `(s)` is still refused |
| `undeclared_entry_report_names_the_parent` | assertions only | the notice's diagnostic names `text`; the lock's refusal names the parent's file and `(mod str)`; neither says "a version that compiles" |
| `type_command_on_deep_nesting` | assertions only | at each of the four depths `/type` succeeds exactly when evaluating the same expression does; never `stack exhausted`; a following expression evaluates |
| new `nesting_limit_exact_boundary` | restated in §19.11 after `arch`'s ruling | — |
| new `begin_generated_definition_origin_survives_to_later_turn` | `(begin (mk) (defn other [] 3))`; next turn `(defn k [] 2)` | refused as §9.6.1's redefinition of a generated definition, and `(k)` yields 1. Control: `(defn other [] 4)` is accepted and `(other)` yields 4 |
| new `begin_macro_only_member_keeps_shrinking_refusal` | `factory` generates macros `a` and `b`; it is redefined to emit only `a`; then `(begin (factory))` | the same refusal as the bare `(factory)` gives, and `(a)` and `(b)` expand as before. In a file-backed session the first `(begin (factory))` is saved as one entry and a restart has both macros |
| new `begin_discovery_completes_after_mount_owner_wait` | `(begin :p.ghost/T 1 (defmacro later [] …))`, `p` compiling and providing no `ghost` | the annotation is refused naming `p.ghost`, and `(later)` afterwards is an unresolved name. Control: `p` providing `ghost` with `T`, where `(later)` expands |
| `refused_child_save_stays_refused` | answered by `design`(int); restated in §19.11 | — |

**The batch for `dev`(`src/`).**

- The review's two blocking findings; the last two new cells above are
  their e2e reds, expected red until built.
- The detection statement for the two expanded-once module tests.
- No accepted red of §19.7 is a `src/` defect. The nesting boundary is
  `dev`(frontend)'s.

### 19.11 The refused-child save, restated

`design`(int) ruled for the build on 2026-12-08 (load-drive design §2.1):
`/mod` onto a child its parent does not declare is REPL §3.9's unknown
module, and only a module the session already holds records the
*undeclared* cause. For the next `test` dispatch; not probed.

| Cell | Fixture | Requires |
|---|---|---|
| `refused_child_save_stays_refused` | REPL on the dotted entry `text.str`; the parent's file exists and does not declare `str`. The entry's own file is saved with compiling source; then the parent's file is saved with `(mod str)` | the own save reports the same refusal naming the parent, never `[updated:`, and an expression is still refused as locked. The parent's save clears the lock and the entry's function yields the saved value |
| new `mod_onto_undeclared_child_is_unknown_module` | REPL on `user`; `x` exists without `(mod y)`; `/mod x.y`; an expression; a save of the child's file; then a save of `x` adding `(mod y)` and `/mod x.y` again | the first `/mod` reports `x.y` unavailable naming `x`, the prompt stays `user`, the expression evaluates, and the child's save prints nothing. The second `/mod` switches and the child's function yields |

- The second cell keeps the legs the first one had that were already
  green, under the name of what they show.

**The nesting boundary, restated.** `arch` ruled on row NL-1 on 2026-12-08:
the limit is 512, counted over the whole top-level form, which is level 1.
This replaces §19.10's `nesting_limit_exact_boundary` row and its intake
line.

| Cell | Fixture | Requires |
|---|---|---|
| `nesting_limit_exact_boundary`, in `tests/s127_nesting_limit.rs` | four points: a bare REPL expression of 512 nested applications, and of 513; a `defn` body of 511, and of 512, in `--run` | bare 512 evaluates and bare 513 is refused; under `defn`, 511 compiles and 512 is refused. Each refusal is the located nesting diagnostic |

- **Red today on one point:** bare 512 is refused (probed, §19.10). The
  other three hold (the `defn` points probed in `--run`).
- **Owner of the REPL red: `dev`(`src/`),** by `arch`'s placement: a level
  the user did not write is counted. Defect line:
  `class=wrong-reject locus=src/ found=S127 owner=/dev`. It moves to
  `dev`(frontend) only if a frontend module test of the bare 512 form is
  refused.
- **A lead, not a finding:** the REPL reports the refusal as a parse
  error, at the innermost application's span.
- **§19.10's `type_command_on_deep_nesting` row stands:** parity with
  evaluation, so it turns with the fix and needs no change.

**`refused_dotted_entry_save_stays_refused`: a defect, to `dev`(`src/`).**
Read from `test`'s §19.10 log and the sources on 2026-12-08; nothing run.

- **Symptom, on the clause:** after the parent's file is created, the
  entry's second save prints no notice at all, neither errors nor
  updated, and the lock stands. Load-drive design §2.1 makes that save the
  remedy.
- **Not the cell:** the first save, made the same way one turn after
  startup, was seen and reported; the second differs in bytes and length,
  and `test` verified both files.
- **Mechanism unconfirmed.** Lead: the refused first save unloads the
  entry, by the review fix that leaves no child table, and its watch goes
  with it. The discriminating control, for the next `test` dispatch as a
  leg of the cell: the parent created before any save, then one save of
  the entry. If that clears the lock, the fault is what the refused save
  leaves behind; if not, the recovery route never worked.
- **Defect line** as `test` wrote it, `class=wrong-reject
  locus=src/session_v4/lifecycle.rs`: the locus is provisional.

### 19.12 The dispatch list for §19.11, and one intake

**§19.11 is complete for one `test` dispatch.** Read against run 12
(9,396 run, 153 failed) on 2026-12-08; `qa` ran nothing.

| Cell | Work | Expected after it |
|---|---|---|
| `refused_child_save_stays_refused` | the dotted-entry fixture of §19.11 | green; red today on the old fixture |
| new `mod_onto_undeclared_child_is_unknown_module` | as §19.11 | green |
| `nesting_limit_exact_boundary` and its `_repl` twin | pin §19.11's four points, adding the `defn` pair; the defect line becomes `locus=src/` with `fixed=S127` | green: `dev`(`src/`)'s fix turned the bare point in run 12 |
| `refused_dotted_entry_save_stays_refused` | add the control leg, the parent created before any save; add `fixed=S127` to its defect line | green, both legs |

**Intake: `repl_refused_turn_succeeds_after_parent_is_fixed`, once in
run 12. A race worth a reproduction, not a flake to record.**

- **Symptom.** After the repairing save, `(p.c/f)` answers that `p.c` has
  no member `f`, and the next two turns say the same. So the session held
  a table for `p.c` without its definitions and kept it.
- **Why it is not a timing artefact of the cell.** A late answer would
  clear on the next turn. This state persisted for three, and nothing
  short of a restart is shown to clear it.
- **What it breaks.** Spec §8.5.4 edge 7, no observable partial module;
  and load-drive design §2.3's falsifier, a table or scheduler entry a
  refused turn created.
- **Mechanism unconfirmed.** Hypothesis: the refused turn's discard and
  the child's scheduler record fall out of step, so the retry's wait
  returns before `p.c` publishes. That makes it a cousin of the race
  `refuse_undeclared_rebuild` closed: both are a scheduler entry
  disagreeing with the tables after a refusal.
- **Rate.** One failure; passes in runs 10 and 11, ten reruns and 32
  concurrent runs. Rerunning will not find it.
- **Defect line for the reduction:** `class=partial-record-update
  locus=src/ found=S127 owner=/dev`, locus provisional. Grade C: wrong
  refusals for the rest of a session, no wrong value, no crash.
- **To `dev`(`src/`), now.** A module test that orders the two events by
  construction: hold the child's compile until the refused turn's discard
  has run, then release it, and require that no table and no scheduler
  entry of the turn remain and that the retry yields 42. With it, an
  executing check at the unload that no unloaded module keeps a scheduler
  entry.
- **Falsifier of the hypothesis:** that test passes with the events in
  that order. The race is then elsewhere, and the next lead is the
  cached restore of `p.c` on the retry.
- **If no deterministic reproduction lands in this sprint,** `qa` files
  the action that carries it, naming this cell as the only witness.

### 19.13 Re-entry of a call that generates a macro and its user

From the walk's re-review on 2026-12-08, its one open finding. For the
next `test` dispatch; `qa` ran nothing, and the outcomes below are the
review's static reading and `dev`(`src/`)'s report.

**The rule.** A macro is visible from the form after its checkpoint (spec
§9.3.4), and a call's emitted forms are top-level forms in order (§9.6).
A re-entered call that emits a changed macro `a` and then a definition
using `a` expands that definition with the new `a`.

Fixture: `factory` emits `(defmacro a [] …11)` and `(defn f [] (a))`. It is
entered; `factory` is redefined to emit 33 for `a`; it is entered again;
then `(f)`. In `tests/s127_module_rules.rs`.

| Cell | Entry form | Requires | Today |
|---|---|---|---|
| `reentered_begin_call_expands_with_its_new_macro` | `(begin (factory))`, both times | `(f)` yields 33, and `(a)` yields 33 | red expected: 11 |
| `reentered_bare_call_expands_with_its_new_macro` | `(factory)`, both times | the same | red expected: 11, by `dev`'s report |
| `reentered_call_first_entry_and_unchanged_macro_control` | both forms. First entry alone; and a re-entry that keeps `a` at 11 and changes `f` to add 1 | 11 after the first entry; 12 after the re-entry. Rejects a re-entry that does not replace `f` at all | green expected |

- **Defect line for both reds:** `class=partial-record-update locus=src/
  found=S127 owner=/dev`: the replacement of `a` leaves `f` built from the
  old one. Locus provisional: the walk holds generated macros until the
  member ends.
- **Whether the bare-call form predates this sprint is unverified by
  `qa`.** The bare cell records the symptom either way. If it is red at
  the sprint's first commit, the defect is older and wave 3 did not
  cause it.
- **A wrong value, silently.** Grade B: the program runs and answers with
  the definition the user replaced.

### 19.14 A generated macro and a later form of the same output, bare call

From `test`'s §19.13 delivery on 2026-12-08; `qa` ran nothing.

**A defect, to `dev`(`src/`); the expectation stands and there is no spec
question.** A bare `(factory)` whose output is a `defmacro a` and then
`(defn f [] (a))` reports `a` as an undefined variable.

- **The spec decides it.** §9.6: emitted forms are treated "as if the
  macro call had been replaced by all of them in sequence". §9.3.4: a
  `defmacro` is available to the forms that follow its checkpoint, by the
  same rule in the REPL and in a file. §9.12.1 applies the checkpoint
  "equally to authored and macro-generated `defmacro` forms". §5.13.2
  confines only the *written* `begin` to the REPL.
- **One mechanism with §19.13's reds, unconfirmed:** on the bare path a
  generated macro is not visible to later forms of its own output. With no
  earlier `a` the later form fails; with one, it is built from the old
  `a`. That is why the bare re-entry leg gives 12: it reads the `a` the
  failed first entry left, so that leg passes for the wrong reason.
- **Age unverified.** The existing cell
  `s76_macro_availability::macro_generates_defmacro_available_to_later_use`
  uses the generated macro in a later input, never in the same output.

**For `test`, with the next dispatch: split the control.**

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| new `bare_call_generated_macro_visible_to_later_form_of_its_output`, REPL and `--run` | REPL: `(factory)` once, then `(f)`. `--run`: a file holding `factory`, the call and a `main` returning `(f)` | 11, no diagnostic | REPL red (delivered output); `--run` unknown |
| `reentered_call_first_entry_and_unchanged_macro_control` | drop the bare first-entry clause; keep the `begin` legs and the bare re-entry leg | green | green expected |

- **Defect line for the new cell:** `class=wrong-reject locus=src/
  found=S127 owner=/dev`, locus provisional.
- **Grade C** for this leg: a refusal of a valid program, no wrong value.

### 19.15 After `dev`(`src/`)'s pass: two uncovered cases, the race, the dispatch

From run 13's log and `dev`'s report on 2026-12-08: 9,407 run, 151 failed,
nothing new. `qa` ran nothing; a review holds the tree.

**The two cases the rule does not cover.**

| Case | How much it matters | Disposition |
|---|---|---|
| (a) A bare call whose output holds an expression or a nested call is expanded whole | It breaks spec §9.3.4 and §9.6 as §19.14's case did. On a first entry a valid program is refused; on a re-entry the later form is built from the replaced macro, a silent wrong value. Grade B | Red cells now, below. Fixed this sprint if the bare call can take the `begin` walk; otherwise carried as known-defect guards, owner `dev`(`src/`). The guards are the record; the user is told, not asked |
| (b) In a `begin`, a shrinking output that also holds a non-definition holds its checkpoints back | Regraded B in §19.16. As first judged: little. §9.6.1 refuses a shrinking re-entry whole, so nothing it expanded is kept. What can differ is which diagnostic is reported | One cell, below, status unknown. If red, a guard at grade D, owner `dev`(`src/`) |

- **To `design`(int):** the bare-call splice and the `begin` walk do the
  same work on two paths. Case (a) is what that costs.

**The race: carried as [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md).**
The unload check is not enough to dispose of it. It measures one
mechanism, and `dev`'s ordered tests refuted that mechanism; the symptom
is unexplained. The cached-restore lead is weakened too: the cache-on
twin is green. What remains is the witness cell and the check, and the
action names what a recurrence would show.

**For `test`, one dispatch.** In `tests/s127_module_rules.rs`.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `bare_call_generated_macro_visible_to_later_form_of_its_output` (§19.14) | as §19.14 | 11 | green expected after `dev`'s pass |
| `reentered_call_first_entry_and_unchanged_macro_control` (§19.14) | the split of §19.14 | green | green expected |
| new `bare_call_generated_macro_visible_to_later_expression` | `factory` emits `(defmacro a [] …11)` and the expression `(a)`; a bare `(factory)` | the turn yields 11 | red expected |
| new `bare_call_generated_macro_visible_to_nested_call` | `factory` emits the `defmacro` and `(mk-f)`, where `mk-f` emits `(defn f [] (a))`; then `(f)` | 11 | red expected |
| new `reentered_bare_call_with_expression_uses_its_new_macro` | the first fixture, re-entered after `factory` is redefined to emit 33 | the turn yields 33 | red expected: 11 |
| new `begin_shrinking_output_with_expression_refused_as_shrinking` | `factory` generates macros `a` and `b` and an expression; redefined to emit `a` and the expression; `(begin (factory))` | §9.6.1's refusal is the diagnostic reported; `(a)` and `(b)` expand as before | unknown |
| `repl_refused_turn_succeeds_after_parent_is_fixed` | its failure message carries the module trace, if the trace does not disturb its clauses | unchanged | green |

- **Defect line for case (a)'s reds:** `class=wrong-reject locus=src/
  found=S127 owner=/dev`; for the re-entry cell,
  `class=partial-record-update`. Each names `begin`'s passing twin as its
  control.

### 19.16 Case (b) regraded, and the splice outside the REPL

From the splice review's finding 1 on 2026-12-08, read statically; `qa`
ran nothing. For the next `test` dispatch, in `tests/s127_module_rules.rs`.

**Case (b) is grade B, not D.** §19.15 judged it by its shrinking form.
The review's form does not shrink: the redefined `factory` emits
`(defmacro a [] …33)` and `(mk-f)`, and `mk-f` emits `(defn f [] (a))`. The
direct output omits `f`, so the checkpoints are held; the nested call
restores `f`, so §9.6.1's guard passes; and `f` is already built from the
old `a`. A silent wrong value on a re-entry the spec accepts.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| new `reentered_begin_call_with_nested_definition_uses_its_new_macro` | `factory` emits `a` at 11 and `(defn f [] (a))`; it is entered by `(begin (factory))`; redefined as above; entered again | `(a)` yields 33 and `(f)` yields 33 | red expected: `(f)` yields 11 |
| the same, entered by a bare `(factory)`: `…bare_call…` | as above | the same | unknown |
| control `reentered_call_with_nested_definition_first_entry_control` | the redefined `factory` alone, entered once, both forms | `(f)` yields 33 | `begin` green expected; bare is §19.15's nested-call case |

- **Defect line:** `class=partial-record-update locus=src/ found=S127
  owner=/dev`, locus provisional.
- **§19.15's `begin_shrinking_output_with_expression_refused_as_shrinking`
  stays** as the shrinking leg.

**The splice outside the REPL earns cells.** Spec §9.3.4 states one rule
for the REPL and a file, and §19.14's `--run` leg is the only cell outside
the REPL. Each fixture is §19.14's: `factory`, a call to it, and a use of
`f`.

| Cell | Mode | Requires | Today |
|---|---|---|---|
| `spliced_generated_macro_link` | `--link`, then the binary | 11 | unknown |
| `spliced_generated_macro_cached_restart` | `--run` twice on one cache | 11 both times, no diagnostic | unknown |
| `spliced_generated_macro_saved_as_the_call` | a file-backed REPL session entering `(factory)`, then a restart | the file holds the call once and neither generated form; `(f)` yields 11 after the restart | unknown |

- **Why these three and no more:** each is a route on which the emitted
  forms are rebuilt from a record, not from the call, which is where a
  held checkpoint would show. Re-entry in these modes is not allocated: a
  file is compiled once.
- **These should turn with `design`(int)'s converged walk.** They are
  written now so the walk lands against them.

**Added for the converged walk** (load-drive design §2.7, *Checkpoints are
never held, and §9.6.1 is decided once*). Same dispatch, same file; none
probed. `dev` builds against them.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `reentered_call_with_nested_definition_shrinking_twin`, `begin` and bare | as the first row of this section, but the redefined `factory`'s nested call emits no `f` | §9.6.1's refusal naming `f`; then `(a)` yields 11 and `(f)` yields 11. Rejects a provisional checkpoint left published | unknown |
| `reentered_call_refused_before_entry_end_keeps_its_checkpoints`, `begin` and bare | `factory` first emits macros `a` at 11 and `b`; redefined to emit `a` at 33 and then a form whose expansion fails | the expansion failure is the diagnostic, not §9.6.1's; `(a)` yields 33 and `(b)` still expands (§9.12.1; design §2.7 step 4) | unknown |
| §19.15's three case (a) cells | add `--run` and `--link` legs for the nested-call cell; the expression and re-entry cells stay REPL only, since a file holds no top-level expression and is compiled once | 11 in each mode | red expected in every mode |
| `sibling_splicing_calls_do_not_exhaust_the_stack` | a file of 1,000 top-level calls, each emitting a `defmacro` and a `defn`; `main` calls the last | `--run` yields the value; never `stack exhausted` or a signal | unknown |

- **§19.15's cells agree with §2.7.** Read against it:
  - `begin_shrinking_output_with_expression_refused_as_shrinking` and
    §19.10's `begin_macro_only_member_keeps_shrinking_refusal` both expand
    without a refusal, so §9.6.1's diagnostic is still the one reported and
    the old macros return. Only the moment moves, to the entry end, which
    no clause observes.
  - What does change is a shrinking output whose later form fails: it now
    reports that failure and keeps its checkpoints. No existing cell holds
    that shape; the second row above does.
- **The sibling cell is a crash guard, and earns its place:** an input
  whose size alone exhausts the stack is condition 53's class. The
  1,000 and 4,000 timing is `dev`'s measurement and no cell. If the cell
  takes more than ten seconds in a debug build, `test` returns it and the
  property rests on that measurement.
- **A lead for `spec`, from the design:** §9.12.1 may want a note that a
  checkpoint inside a re-entered call commits with its entry. The second
  row is the behaviour that note would describe.

### 19.17 After the converged walk: what is held, what `test` owes, the close re-read

From run 15's log on 2026-12-08: 9,431 run, 154 failed, nothing regressed
from run 13. `qa` ran nothing; a review holds the tree.

**Held red, pending the user's ruling on §9.6.1 against §9.12.1:** the two
legs of `reentered_call_with_nested_definition_shrinking_twin` and
`begin_shrinking_output_with_expression_refused_as_shrinking`. They assert
that a refused shrinking re-entry returns its macros; the build keeps the
checkpointed one. They change only with the ruling.

**For `test`, the next dispatch.**

| Item | Work |
|---|---|
| `tests/repl_persist.rs`, the defect lines between lines 2518 and 2855 | four name `process_regular_form_with_origin` and one `authored_keys`; neither function is in source. Re-point each to the live locus `dev`(`src/`) names, or add the note that the fix deleted it |
| `sibling_splicing_calls_do_not_exhaust_the_stack` | add a leg whose calls emit `(begin)`, an output that defines nothing |
| new observer `file_call_emitting_an_expression_diagnostic` | a file whose top-level call emits `(begin 1)`. Record the diagnostic; `dev` reports a redefinition of `__expr`. No expectation yet: `qa` classifies it from the output, since an internal name in a diagnostic is REPL §5.5's subject |

**The wave 3 adequacy re-read, prepared.** It runs when the review closes
and the ruling lands. Its inputs are fixed now:

- **Annotations.** 38 annotation rows marked nonconforming cite
  only cells that pass in run 15; they are listed in
  [the re-mark list](s127-census/wave3-remark-candidates.txt) by file and
  line. Each is re-read against its cells' assertions before it is
  re-marked, not flipped from the list.
- **Assertions first reached in this wave** (§19.3, §15.11, §17.3): the
  overlap diagnostic's content; the fallback lock; the bare-`/mod` restore
  leg; the expanded-code nesting clauses; and the continuation clauses of
  the six sibling-overlap cells.
- **The closing count.** A targeted or full run that `qa` reads, against
  [the close list](s127-census/wave3-close-failures.txt) less the 36
  cluster-end cells, plus the three held cells and group 1.
- **Residuals to state at the close:** ACT-1127; the expanded-once clause
  if `dev`'s detection statement is not in; the three held cells.

### 19.18 Wave 3 adequacy

**Wave 3 is adequate, with the residuals below.** Judged on 2026-12-08
from run 17's log (9,435 run, 154 failed), the sources, and three probes
of the built binary. `qa` ran no test.

- **The count reconciles exactly.** 154 = the 122 list names expected at
  close (§19.8) + 29 outside names of group 1 + the 3 held cells. No name
  is outside those three sets.
- **Assertions first reached in this wave were re-read** and fail on
  their clauses when the behaviour is absent: the overlap diagnostic's
  content, the fallback lock, the bare-`/mod` restore leg, and the
  sibling-overlap continuation. One weak clause: the diagnostic helper's
  spelling check is a one-letter substring; the two canonical names carry
  the discrimination.
- **Annotations.** 42 rows now carry wave 3 evidence, across the modules,
  definitions, traits, pattern, nesting and REPL chapters; every cell
  they cite passes in run 17. The types chapter's condition 54 row is
  untouched: it is wave 4's.

**Classifications.**

| Item | Classification | Route |
|---|---|---|
| `(begin 1)` emitted at a file's top level, silent | A defect older than the walk, probed: one top-level expression in a file, written or emitted, is accepted and never evaluated; two are refused as a redefinition of `__expr`, an internal name. Spec §2.1 admits top-level expressions in interactive mode only. `class=silent-accept`, and `wrong-diagnostic` for the pair; grade D | Cells below; owner `dev`(`src/`), next sprint unless scheduled. `spec` is told that §2.1 implies the refusal and does not state it |
| The removed sibling reconstruction | `qa`'s allocation was infeasible, not a product timeout alone. Probed: a module holds at most 1,024 definitions; 400 calls each emitting a macro and a function exhaust the slot table. Below that, generated chains grow quadratically: 100 calls 4.1 s, 200 calls 14.1 s, against 0.4 s and 1.0 s for the same forms written. A performance finding; appendix C sets no bound | Usability finding to `design`(int). The crash guard stays the empty-output leg; stack depth under definition-producing siblings rests on `dev`'s measurement, asserted |
| The expression-yield cell | Earns one fence. A file form holding an expression-position macro call and a reference to an unloaded module yields its value under `--run` and at the REPL | Below; green expected |

**For `test`, the next dispatch.**

| Cell | Fixture | Requires |
|---|---|---|
| `file_top_level_expression_refused_neg`, written and emitted | a file holding `1`, or a call emitting `(begin 1)`, before `main` | a located refusal that names no internal symbol. Red expected: exit 0 |
| `file_two_top_level_expressions_diagnostic_neg` | two such forms | the same refusal, never `__expr`. Red expected |
| `expression_position_expansion_survives_a_load_gap`, `--run` and REPL | `(defn g [] (primitives/add-i64 (one) (dep/value)))`, `one` a macro, `dep` unloaded | 43 with no diagnostic |
| `tests/s127_module_rules.rs`, the citation near line 3600 | the link checker reads its second section as one of appendix C | one citation per comment line |

**Residuals of wave 3.**

| Residual | State | Authority |
|---|---|---|
| The three held shrinking cells | red; they assert that a refused shrinking re-entry returns its macros | the user's ruling on §9.6.1 against §9.12.1 |
| Group 1, 27 cells and two `exemplar_web` cells unverified as the same cause | red | the user's ruling on the stdlib `testing` module |
| [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md) | one unexplained failure; the cell and an armed unload check watch for it | `dev`(`src/`), carried |
| Finding 7, the marshal releaser | not evidenced by `qa`; held for intrinsics | wave 5 |
| The expanded-once clauses | measured, by `dev`(`src/`)'s account: with a second invocation planted in `invoke_recognized`, `a_gap_inside_a_calls_output_resumes_the_output` counted 2 for 1 and `a_gap_at_depth_invokes_each_held_call_once` counted (2,2) for (1,1); the plant was then removed. No e2e observer exists | closed; not a residual |
| A file's top-level expression | red cells owed, above | `dev`(`src/`) |
| The 1,024-definition capacity and the quadratic generated chain | carried as ACT-1128; the capacity's diagnostic has a red cell allocated (§19.19) | `dev`(`src/`); the user through `spec` for the cap |
| Stack depth under definition-producing sibling calls | asserted on `dev`'s measurement | `dev`(`src/`) |
| The 122 list names | red, owned by waves 4 and 5 and the checkpoint (§19.8) | as listed |

### 19.19 The capacity diagnostic, and the chain cost carried

From `design`(int)'s assessment on 2026-12-08 (load-drive design §4.4) and
`qa`'s §19.18 probe. For the next `test` dispatch; nothing run.

**The chain cost is carried as
[ACT-1128](../../sprints/actions/ACT-1128-generated-definition-chain-compile-cost.md),**
with its falsifier and the open question on whether a module cap should
exist. No cell: a compile-time cost has no failing test.

**The capacity's diagnostic is a defect older than S127.** A file of 1,100
`defn`s is refused as a type error located at its first form, "in
expansion of" that form. A typed exhaustion exists and maps to a codegen
diagnostic, so the kind or the location is lost between them.

| Cell | Fixture | Requires | Today |
|---|---|---|---|
| `module_capacity_diagnostic_is_located_at_the_exceeding_definition`, `--run` and REPL, in `tests/spec_05_definitions.rs` | `--run`: a file of 1,100 one-line `defn`s and a `main`. REPL: the same file loaded by import from `user` | a refusal that states the capacity, is not reported as a type error, names no expansion, and is located on the line of the first definition past the capacity, not line 1 | red expected (probed for `--run`: type error at the first form) |
| control `module_under_capacity_compiles` | 1,000 `defn`s | `main` yields the last one's value | green expected |

- **Defect line:** `class=wrong-diagnostic locus=src/ found=S127 owner=/dev`,
  locus provisional; `design`(int) names the typed error
  `SlotMintError::Exhausted` and `got_exhausted_error` as the path.
- **Grade D:** the program is refused either way; the report misleads.
  Fixed next sprint, as a known-defect guard until then. `qa` sees no
  reason to pull it into S127.
- **The exact first-past-capacity line is not asserted as a number:** the
  cell finds it by halving, since the slots a file spends before its own
  definitions are not specified.

**Added 2026-12-09, same dispatch: the duplicate-impl cells pass by
accident.** With wave 4's staging carrier in, a second `impl` of one pair
in a cluster is refused with an internal message: a debug rendering of a
module error that names a staging token and a mangled impl key, at span
`0..0`. `tests/impl_redefinition_dispatch.rs::s127_duplicate_impl_pair_neg_run`
and `_repl` accept it, because they ask only for `error`, `Val` and `Int`
on one line. Read from source; nothing run.

| Cell | Change | Requires |
|---|---|---|
| `s127_duplicate_impl_pair_neg_run`, `_repl` | the diagnostic clauses | the refusal says the impl is a duplicate, names the trait `Val` and the type `primitives/Int`, and is located at the second `impl`: its line under `--run`, a span inside it at the REPL, never `0..0`. It holds none of `ModuleError`, `staging token`, `impl$` or `typecheck error:`. Neither body dispatches; `--run` exits 1. Red expected until the refusal is built |
| new `s127_two_impls_of_distinct_pairs_in_one_cluster_control` | the same cluster with the second `impl` for `primitives/Bool` | accepted; each call dispatches to its own body |

- **Contract word:** `duplicate`, as §15.6 fixed `overlap`. Spec §5.4.5
  calls the forms a duplicate.
- **Defect line** becomes `class=wrong-diagnostic
  locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S127
  owner=/dev`: the cluster is refused, by the wrong report.
- **ACT-0985 item 1 stays with `dev`(typecheck) in wave 4.** The refusal
  is made where impls register, which is typecheck's.

**`s126_allocation_failure_link_names_cause`: a load-sensitive fixture,
recorded here.** It failed in two full runs of this sprint and passes
alone. Both times its *control* failed, before the clause: under the
256 MiB address-space limit the linked program could not start its worker
pool, error 11. The cell's own message says so, "limit maintenance".

- **Needs one thing, with the next dispatch:** `test` puts
  `process_resource_failures` in a serial nextest group, so its limit is
  not measured against the suite's load. No retry: a retry would hide a
  real failure of the control.
- **Falsifier of "load only":** the control fails when run alone, or the
  40-doubling leg fails. Either is a product matter.
- **A lead for wave 5, not a finding:** the runtime reports the failed
  thread start as "the worker pool already exists".

### 19.20 Row SH-1's `src/` step: the module evidence reconciled

From the wave 4 `src/` review's finding 3 on 2026-12-09, read against
`src/worker/impl_shell_tests.rs` and the staging owner's design
([s117 §2.4.1](../../design/int/s117-conformance-recovery.md)). Nothing
run. These are `dev`(`src/`)'s module tests; no e2e cell changes.

**What tells the two faults apart.** A missing discard leaves a shell
live. A missing commit, in a session, lets the token's drop roll the
shell back, so a published impl stops dispatching; the suite's impl cells
hold that. Without a session the drop cannot roll back, so the shell
stays live and a refusal is reported. So the refusal record is the only
observation that separates a commit from a leak there.

| Test | Change | Must observe |
|---|---|---|
| `the_session_less_path_commits_its_impl_shell` | assert the refusal record is empty before clearing nothing; do not clear it | one live shell and no refusal. With `shells.commit()` removed the test fails on the refusal |
| every discard test, through `assert_discarded` | the same assertion | no shell and no refusal. A discard the table refused would otherwise pass on the fresh impl alone |
| new: publication into a refused target | the early return of `publish_prepared_generation_with`, which `a_refused_publication_restores_the_prior_impl_shell` does not take | no shell, no refusal, the key takes a fresh impl, and the route returns well inside the 5 s rollback wait. A guard still held when the owner drops shows as the held-table refusal or as the wait |
| new: the checkpoint's scratch tokens | see below | see below |

- **"Unreachable" does not settle the checkpoint row.** `dev` reports that
  no legal macro clause holds an `impl`, so a scratch table never holds a
  token. That is asserted. The transfer code then has no execution, and
  a row the design states has no evidence. One of two, `design`(int)'s
  choice:
  - **delete the transfer** and let the types crate's drop check on a
    staging table stand as the measurement: a checkpoint that ever holds a
    token fails every debug run. This is the smaller code;
  - **keep it, with a construction-level test:** hold a token on a scratch
    table directly, run the checkpoint's assembly, and observe that the
    scratch table drops clean, that a discard of the assembled owner
    removes the shell, and that a publish keeps it.
- **Either way the drop check's detection proof is owed** in this
  change-set, as §2.4.1 already says: a planted caller that skips the
  take turns a module test red, and the suite is silent without it.
- **Detection statements owed for the changed tests:** each is shown red
  once against its plant, the removed commit and the removed guard
  release, as `dev` did for the expanded-once tests.

**Added from the re-review, 2026-12-09** (its findings 1 and 2; read from
the review, the test file and s117 §2.4.1; nothing run).

**The restored shell must differ from the candidate.**
`a_refused_publication_restores_the_prior_impl_shell` uses two impls with
one shell and different bodies, so a skipped rollback passes it.

| Change | Must observe |
|---|---|
| The trait gains a second method with a default. The prior impl overrides it, returning a value of its own; the candidate omits it | after the refused publication: the live shell's record equals the one read before staging, method keys included; the second method still returns the prior impl's value, not the default; then the fresh impl is accepted |

- **Why two observations:** the record comparison names the fault; the
  call shows it reaches dispatch.
- **Detection proof:** with the rollback skipped and the token released
  in that exit, the test is red on both.

**The three drain sites, reached through production callers.** The
held-home test's helper settles for itself, so it passes with no drain
site built. Each test below starts the same way and calls neither the
helper's settle nor the drain function.

*Start:* another thread holds the trait home's table; a publication fails
and drops its owner; observe one pending rollback and the shell still
live; release the table.

| Site | Reached by | Must observe |
|---|---|---|
| The end of a code turn | one ordinary turn with no dependency gap, an arithmetic expression | when the turn returns: no pending rollback and no shell. Then the same impl is evaluated again and is accepted, with no "active staging token", and dispatches |
| A compile worker's start of a cluster pass | a module compile driven through the scheduler with no code turn, as startup does | when that module's wait returns: no pending rollback and no shell |
| The return of `wait_execution_ready` | the `--run` startup path up to the trampoline | at the return: no pending rollback and no shell, so none is queued while the program runs |

- **Negative leg, once:** with the table still held, a turn ends and the
  rollback stays pending and is not reported as a refusal.
- **Detection proofs, one per site:** with that site's drain removed, its
  own test is red. A test that stays green under its plant is reaching
  another site and does not evidence its own.
- **No e2e cell.** The user-visible symptom needs a background reader to
  hold a table at one moment, which no cell can order. The property is
  module evidence, graded measured once the three proofs are stated.

### 19.21 Row SH-1: the restore row, and adequacy across three surfaces

Judged on 2026-12-09 from `dev`(`src/`)'s report, the review record and the
sources. `qa` ran nothing and read no run log for this pass; the suite
figures are `dev`'s (9,466 run, 150 failed, the set of its run 21).

**The restore row: `qa`'s premise was wrong; the row stays and is
re-described.** A shell lists the trait's methods, so a re-impl of one key
from one module stages a shell identical to the prior. Restoring it
changes nothing a test can read.

- `a_refused_publication_restores_the_prior_impl_shell` evidences that a
  refused re-impl leaves the prior impl running and the key free. It does
  not evidence the rollback, and its comment should say so.
- **The restore itself is held where shells can differ,** in the types
  crate: `staged_impl_shell_rolls_back_absent_and_prior` stages a
  replacement over a different prior and reads the prior back.
- **That the binary rolls back on that exit** is structural, not a row:
  one `Drop` discards on every exit, and the ten discard and drain rows
  go red when it skips.
- **Optional, not owed:** a candidate staged from another module, if
  typecheck can stage one for a key another module holds. `dev` states
  whether it can. If it cannot, the differing-prior case is
  unconstructable in the binary.

**Adequacy.**

| Surface | Judgement | Basis |
|---|---|---|
| `cranelisp-types` | adequate | the staging and rollback rows, and the drop check shown on both legs |
| `cranelisp-typecheck` | adequate for the deposit | its single-impl arm shown red against a planted fault. A plant in a helper is a detection proof; no permanent hook is required |
| `src/` | adequate, on one condition | one row per drain site through a production caller, each red only under its own plant; the negative leg; ten rows red under the skipped rollback |

- **The condition on `src/`:** the drain no longer blocks, which departs
  from s117 §2.4.1. If `design`(int) accepts it, "no pending rollback
  after a drain site" holds only for tables that were free, and one row is
  owed: two pending rollbacks for two homes, one held. After a site the
  free one is drained and the held one is still pending and unreported;
  after its release, the next site drains it. If `design`(int) restores
  the blocking drain, nothing is owed.
- **Open beside SH-1, not part of it:** a second `impl` of one pair in a
  cluster still reports the staging token's internal message. The
  tightened cells of §19.19 are owed to `test`, and the refusal to
  `dev`(typecheck) under ACT-0985 item 1.
- **No e2e cell holds the queued-rollback symptom** (§19.20). It is
  module evidence, graded measured by the per-site proofs.

**Final judgement for `src/`, 2026-12-09: adequate.** `design`(int)
accepted the non-blocking drain, and the row it made owed is in:
`a_held_home_holds_back_only_its_own_rollbacks`, red with per-home ordering
undone. The session's teardown drain is asserted empty, and a holder kept
past teardown fails that assertion. From `dev`'s report; `qa` ran nothing.
Row SH-1 is adequate on all three surfaces.

**A second impl from another module: no defect by the text, and a
question for `spec`.** `dev` probed: `t` holds trait `Size`, type `A` and
their impl; at the REPL in `user`, `(impl Size A …)` is accepted and
dispatch uses it.

- **What the spec says.** §7.12.1: no orphan rules, any module may define
  an impl for a pair. §5.4.5 and REPL §18.7: in a later turn, re-entering
  an impl for a pair replaces the previous one, at pair grain. §5.4.5's
  duplicate refusal is within one cluster. Read together, the REPL turn
  is a replacement, and it conforms.
- **What the spec does not say.** Whether the replacing module may differ
  from the holding one; and what a program is when two files each hold an
  impl of one pair. §7.11.2 makes coherence global and §7.3 speaks of
  "competing implementations" without ruling on them. So a session that
  replaces `t`'s impl from `user` and saves may not restart as it ran:
  both files now hold the pair.
- **Route:** `spec` puts it to the user. Not a defect intake, so no red
  cell. One observer for `test`, next dispatch,
  `impl_of_one_pair_in_two_modules_observer`: two files each with the
  impl under `--run`; and the REPL turn above, a save and a restart.
  Record what each reports and dispatches to. `qa` classifies after the
  ruling.

**The cross-module restore row is now wanted.** It can be built, so the
rollback of a differing prior is reachable in the binary and unevidenced
there. `dev`(`src/`): a candidate from `user` for the key `t` holds, its
publication refused; observe the live shell's impl module is `t` and the
call returns `t`'s value; red with the rollback skipped. If the user
rules the cross-module impl out, the row goes with it.


### 19.22 After wave 4 part B: four attributions and one test delta

From run 27 on 2026-12-09: 9,480 run, 61 failed, six newly red. Read from
source and the run's log; `qa` ran nothing. This section is the whole of
what `test` owes: it replaces the open parts of §19.18, §19.19 and §19.21.

**1. The four `s124_1073_*` reds are fixture faults. §7.1 decides it; no
ruling is needed.** The fixtures write `(deftrait Size (size [self] Int))`
with no import of `Int`. §7.1: the trailing element is a return type if
and only if it resolves as a type. `Int` does not, so `size` is a default
method whose body is `Int`. §7.1.5: an undefined name in a default body is
reported when an `impl` inherits it, not at the declaration. Both impls
override, so nothing is reported and the string-returning `size` has
nothing to conform to. The file legs then fail on a missing `main`.
ACT-1097 removed the shortcut that hid this; the build conforms.

- **The silent change of meaning is a usability finding,** filed as
  ACT-1129 (since ruled as S127-Q6 and deleted; §19.40)
  to `spec`: whether the declaration warns. It does not hold up wave 4.

**2. `s124_trait_scalar_neg_unimported_return` asks for a refusal the spec
does not give.** `qa`'s S124 allocation expected the declaration refused.
By §7.1 with §7.1.5 it is accepted, as
`s124_default_undefined_declaration_accepted` in `tests/spec_07_traits.rs` (since renamed, §19.40)
already holds for `(nosuch self)`. `dev`'s reading is right and the cell
is `qa`'s error. The parameter and higher-kinded cells are unaffected: a
parameter annotation is always a type, and they are green.

**3. The spec supports the ACT-1080 guards.** REPL §5.3 names the expected
type and the actual, inferred type. Spec §2.3.8: the inner form's inferred
type must unify with the annotation. For `:Float 42` the annotation is
what is expected and `Int` is what is inferred, so the message is
`expected primitives/Float, got primitives/Int`, as the tree now prints.
The two `spec_08_modules` cells pinned the exchanged order when it was the
defect.

**4. A default body that calls its home module's definition, impl
elsewhere: a defect, older than S127.** Fixture: `th.cl` holds
`(defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))` and
`(deftrait HomeDefault (req [self] self) (choose [x] :primitives/Int (pick x)))`;
`main.cl` imports `HomeDefault`, `req` and `choose`, not `pick`, implements
the trait for `primitives/Int` with `req` only, and yields
`(add-i64 40 (choose 1))`.

- **Expected: 41.** §8.6 resolves a name in the module that holds the
  form, and the body is written in `th`. §7.1 already resolves the same
  element there to discriminate it. Typecheck agrees for the plain
  helper: it accepts, and codegen then fails.
- **Seen (`dev`'s report):** plain helper, `undefined function: pick` at
  codegen, at HEAD and in the tree. Overloaded helper, a codegen failure
  at HEAD and a typecheck failure in the tree.
- **Attribution is of the symptom only.** No control has run. Owner
  `dev`(typecheck), provisional: the inherited default is built there
  (`generate_default_methods`) and the backend's message is its report of
  a call with no resolved target. `dev` confirms or re-routes with the
  first control below.
- **Grade C:** a conforming program is refused, with a workaround
  (override, or implement in the home module). Not on the S127 path; a
  known-defect guard until scheduled. No action: the red cells are the
  record.
- **For `spec`, not blocking:** §7.1.5 does not say in words where a
  default body's names resolve. One sentence would close it.

#### The delta for `test`

One dispatch. Free-standing fixtures, no stdlib, `// spec:` on each.

| # | Cell | Change | Requires | Expected |
|---|---|---|---|---|
| 1 | `S124_1073_TYPES`, `tests/spec_05_definitions.rs` | write `primitives/Int` for the bare `Int` | nothing else changes. `s124_same_cluster_overload`'s header imports `primitives` whole and is green: leave it | the four `s124_1073_*` reds green |
| 2 | `s124_trait_scalar_neg_unimported_return`, `tests/spec_03_types.rs` | replace by three cells, no prelude, `--run`: `s124_trait_scalar_unimported_return_is_default_declaration_accepted` (the declaration and a `main`: exit 0); `…_inheriting_impl_refused_neg` (add an `impl` of `T` for `primitives/Bool` that defines no method: exit 1, one error that names `Int` as an undefined name, located at the `impl` line, not `unknown type`); `…_overriding_impl_control` (the impl defines `f`: exit 0) | drop the defect line; cite §7.1 and §7.1.5 | green |
| 3 | `annotation_type_mismatch_is_unify_error`, `annotation_in_paren_unify_precedes_not_a_function`, `tests/spec_08_modules.rs` | assert `type mismatch: expected primitives/Float, got primitives/Int`; correct the comments; add the `§5.3` citation | the second keeps its `got (Fn` exclusion | green |
| 4 | new `default_body_calls_home_module_function`, `--run`, `--link`, REPL, in `tests/spec_07_traits.rs` | the fixture of item 4 | yields 41; the output holds no `codegen error` and no `undefined function` | red |
| 5 | new `default_body_calls_home_module_overloaded_function`, same modes | `pick` with the two arities above, called at `Int` | yields 41; no error | red |
| 6 | controls for 4 and 5 | `default_body_home_function_impl_in_home_module_control`: the `impl` moved into `th.cl`. `default_body_home_function_also_imported_control`: `main.cl` also imports `pick` | each yields 41. Report the second's result if it differs: it separates a scope fault from a missing record | green expected |
| 7 | `s127_duplicate_impl_pair_neg_run`, `_repl`, `tests/impl_redefinition_dispatch.rs` | §19.19's clauses, with the built message: the line holds `duplicate implementation of trait`, `Val` and `primitives/Int` | located at the second `impl`, never `0..0`; none of `ModuleError`, `staging token`, `impl$`, `typecheck error:`; neither body dispatches; `--run` exits 1 | green; the defect line gains `fixed=S127` with `class=wrong-diagnostic` |
| 8 | new `s127_two_impls_of_distinct_pairs_in_one_cluster_control` | §19.19 | each call dispatches to its own body | green |
| 9 | new `module_capacity_diagnostic_is_located_at_the_exceeding_definition`, `--run` and REPL, and control `module_under_capacity_compiles`, `tests/spec_05_definitions.rs` | §19.19, unchanged | as stated there | red, control green |
| 10 | `.config/nextest.toml` | a serial test group holding the `process_resource_failures` binary | no retry | `s126_allocation_failure_link_names_cause` stable in a full run |
| 11 | new `impl_of_one_pair_in_two_modules_observer` | §19.21 | records, asserts no outcome; `qa` classifies after the ruling | green |

- **Defect lines for 4 and 5:** `class=wrong-reject
  locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods
  found=S127 owner=/dev`, with "provisional" after it. Both cite spec
  §7.1.5 and §8.6.
- **Cells 4 and 5 must fail on the clause.** A fixture that fails to load
  `th.cl`, or to import the trait, is a setup failure: the control in row
  6 shows the fixture is sound.
- **Row 2's refusal cell may be red.** If the inheriting impl is refused
  with another kind or location, `test` reports the text and leaves it
  red; `qa` attributes.

**Not owed: the file-expression repairs.** The `check_clauses` exit
parameter and the three fixtures that relied on a file's top-level
expression (the scaffold `user.cl`, golden CLIF entry 04, the `--run`
app) are delivered: `check_clauses` takes the expected exit, and none of
the cells is in run 27's failures. §19.18's table is delivered too, and
its citation repair: the link checker reports no mis-cited row.

**What run 27 leaves red, by this reading:** these seven fixture faults;
the three held shrinking cells; the ten `s127_impl_fixed` cells, built
later in wave 4; and names on the wave 5 and checkpoint list. `qa` has
not re-derived the 61 against the reference list; the wave 4 adequacy
re-read does that.

**Two citations repaired, 2026-12-09.** Wave 4 part B removed the function
`callee_has_keyed_carrier` and the module test
`trait_qualified_primitive_operator_collapses_to_builtin`. This document
now cites their files only, and spec §7.4.2a's band names the replacement
test. Two things remain for others: the `// defect:` lines of the 1075 and
1065 cells still name the removed function (`test`, row 12 of this
dispatch: the locus becomes the file, with `fixed=S127` where the cell is
green); and [typecheck audit, S124](https://github.com/alilee/cranelisp/blob/8d983bae5a32e83c7ca6ebcd6a53cee92ad86854/audits/cranelisp-typecheck-s124.md#L216), line 216 cites it (`audit`).

### 19.23 Acceptance of §19.22, two attributions, and cells for three review findings

From `test`'s delivery on 2026-12-09: 9,505 run, 69 failed; 54 of run
28's reds remain and 15 new cells are red. Read from `test`'s log and the
sources; `qa` ran nothing.

**Accepted, with the two returns below.** Rows 1, 3, 7, 8, 10, 11 and 12
are green as allocated. Rows 4, 5 and 9 are red on their clauses: `pick`
unresolved (`undefined function` at codegen, plain; `undefined variable`
at typecheck, overloaded), and the capacity refusal reported as a type
error "in expansion of" a form. The 15 new reds are these eight, the six
of row 6 and the one of row 2. Row 10 is one green full run, not yet a
measure of stability.

**Row 2: a product defect in the frontend, and the cell fails for the
wrong reason.** `(impl T primitives/Bool)` is refused at parse: "impl
requires trait name, target type, and at least one method". Spec §2.2.4
writes `impl_method*`, and §7.3 requires definitions only for methods
without defaults, so a method-free impl is a legal form. Owner
`dev`(frontend), `crates/cranelisp-frontend/src/ast_builder.rs`. Grade C:
a conforming program refused, with a workaround (override one method).
The inheritance clause is undemonstrated behind it. For `test`:

| Cell | Change | Expected |
|---|---|---|
| `s124_trait_scalar_unimported_return_inheriting_impl_refused_neg` | the trait gains a required method, `(deftrait T (g [self] self) (f [self] Int))`, and the impl defines `g` only. Clauses unchanged | green; if red, on the clause |
| new `impl_with_no_methods_inherits_every_default`, `--run` and REPL, `tests/spec_07_traits.rs` | a trait whose one method has a default body; an impl with no method; a call | yields the default's value. Red. `// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S127 owner=/dev`; cite §2.2.4 and §7.1.5 |
| control `impl_with_one_override_inherits_the_rest` | the trait has two defaulted methods; the impl overrides one | green |

**Row 6: the six "also imported" reds are the product defect, and `qa`'s
expectation was a guess.** They fail exactly as their subjects do. So
bringing `pick` into the implementing module's scope does not repair the
call: the fault is not a lookup rooted in the impl's module. The home-impl
controls are green, so the fixtures load. Not a test defect and not a
fixture fault.

- For `test`: the six lose "control" from their names
  (`default_body_home_function_also_imported`) and take rows 4 and 5's
  defect line. They stay red.
- For `dev`(typecheck), still the provisional owner: the inherited
  default synthesised in a foreign module carries no resolved target for
  a home-module callee, whatever the foreign module imports. Still a
  symptom with one discriminator; no mechanism is confirmed.

**The three part A review findings each need an e2e cell as well as the
module test.** Each is observable in a whole program, and the suite's
present cells pass over all three. For `test`, in the dispatch that
follows `dev`'s fixes; `--run` and REPL each, no prelude.

| Cell | Fixture | Requires | Before the fix |
|---|---|---|---|
| `recursive_group_member_not_generalised_within_group_neg`, `tests/spec_03_types.rs`, §3.5.2 and §3.10 | `(defn f [x] (if true true (g x)))` and `(defn g [x] (if (f true) (f 1) true))` | refused with a type mismatch between `Bool` and `Int`, located in `g` | accepted |
| its control | `g` outside the group: `f` does not call it | accepted | accepted |
| `parameter_named_like_a_definition_adds_no_dependency`, `tests/spec_03_types.rs`, §3.5.2 and §8.6 | `(defn use [] (if (id true) (id 1) 0))` and `(defn id [use] use)`, both orders | accepted; yields 1 | refused |
| its negative | `id` does call `use`: a real cycle | the two instantiations are refused | — |
| `qualified_constrained_call_beside_imported_namesake`, `tests/spec_08_modules.rs`, with the 1075 cells; `--link` too | local constrained `f` over `[Int a]`, imported constrained `m/f` over `[Bool b]`; the call `(test/f 0 1)` spelled with its module | compiles and yields the local `f`'s value | review predicts the mono demand is dropped: a codegen or link failure |
| its twin | the same call to `m/f` by qualifier | yields the import's value | — |

- **These are regression cells.** `dev` reports each fix's red state from
  its module test; `test` writes these after, so no defect line. If
  `test` reaches them first, they carry `class=wrong-accept`,
  `wrong-reject` and `carrier-loss` in that order, locus
  `crates/cranelisp-typecheck/src/program/order.rs` for the first two and
  `crates/cranelisp-typecheck/src/program/mono_collect.rs` for the third.
- **The third fixture is the reviewer's by description only.** `test`
  reports if the pair cannot be declared as written.

### 19.24 Acceptance of §19.23, one cell corrected, and cells for the part B findings

From `test`'s delivery on 2026-12-09: 9,524 run, 71 failed; run 29's 69
and the two halves of the method-free repro. Read from `test`'s report
and log; `qa` ran nothing.

**§19.23 is accepted.** The method-free pair is red on the parser's
refusal with its override control green. The six renamed cells are red on
`pick`. The nine cells for the part A findings are green.

- **Those nine are asserted, not measured, as e2e instruments.** They
  were written after the fixes, so none has been seen red. `dev`'s
  module tests hold the red-first proof at the seam. Falsifier: reverting
  any of the three fixes leaves its e2e cell green.

**`s124_trait_scalar_unimported_return_inheriting_impl_refused_neg`: a
test expectation error, `qa`'s.** §7.1.5 fixes *when* the undefined name
is reported: when an impl inherits, not at the declaration. It does not
fix the location. The build reports it once, on the inheriting impl and
only then; the message names the impl ("impl of trait `T` for
`primitives/Bool`: method `f` does not conform") and the location is the
undefined name itself, `user.cl:1:39`. That conforms, and it is the more
useful place. No owner on the product side. For `test`: the location
clause becomes the name's own position in the declaration, and a clause
is added that the diagnostic names the trait and the implementing type.
Green expected.

**Each part B finding needs an e2e cell beside its module test.** Each is
a valid program refused, visible from outside, and the suite's cells pass
over it. For `test`, after `dev`(typecheck)'s fixes; `--run`, `--link`
and REPL unless noted; no prelude.

| Cell | Fixture | Requires | Before the fix |
|---|---|---|---|
| `s127_1074_concrete_receiver_impl_calls_later_overload`, with the `s124_same_cluster_overload` cells in `tests/spec_05_definitions.rs`, §5.4.5 | `(deftrait T (f [x] primitives/Int))`, `(impl T primitives/Int (defn f [x] (h x)))`, then `(defn h ([x] 1) ([x y] 2))`; a call `(f 5)`. Both orders of the impl and `h`; at the REPL as one `begin` | compiles; yields 1 | refused in the order written (review, static) |
| `s127_impl_head_type_named_like_a_constructor`, `tests/spec_07_traits.rs`, §7.3 and §8.6.4 | `(deftype Target A)`, `(deftype Other Target)`, `(deftrait T (f [x] self))`, `(impl T Target (defn f [x] x))`; a call on `A` | compiles; dispatches to the impl | refused as ambiguous |
| its negative | the head names a constructor only: `(impl T A …)` | refused; the diagnostic says `A` is not a type | — |
| `s127_1076_self_inside_function_result_dispatches`, with the `s124_1076_*` cells in `tests/spec_07_traits.rs`, §7.4 | `(deftrait Make (make [] (Fn [self] primitives/Int)))`; impls for `primitives/Bool` and `primitives/Int` returning different constants; `(make)` annotated `:(Fn [primitives/Bool] primitives/Int)` and applied | yields the `Bool` impl's value | refused as ambiguous |
| its negative | the same call with no annotation and no use that fixes `self` | refused as ambiguous | — |

- **Regression cells, no defect line,** as §19.23's. If `test` reaches
  one before its fix it carries `class=wrong-reject
  locus=crates/cranelisp-typecheck/src/traits/impl_check.rs` (the first
  two) or `…/traits/dispatch.rs` (the third), `found=S127 owner=/dev`.
- **Fixtures are the reviewer's, unrun.** `test` reports any that cannot
  be declared as written and keeps the nearest that can.

**Wave 4 adequacy is `qa`'s after these fixes,** review's allowance being
spent. It will rest on: the full run after `dev`'s part B fixes, each
red traced to an open defect or a later wave; these six cells and
§19.23's nine green; `dev`'s red-first statement for each of the six
findings; and the reference list re-derived, which `qa` has not done
since wave 3's close.

### 19.25 A home overload must not capture the implementing module's own name

From review of the default-body fix, 2026-12-09; a static finding, nothing
run. Checking an inherited default enters the trait home's overloaded
`pick` in the shared tables under the bare key; a later unshadowed `pick`
in the implementing module is then read as the home's. §8.6 resolves a
name in the module that holds the form, in both directions. Owner
`dev`(typecheck), with its module test. For `test`, after the fix;
`--run`, `--link` and REPL; no prelude; in `tests/spec_07_traits.rs` with
the `default_body_*` cells, built on `home_default`'s fixture.

| Cell | Fixture | Requires | Before the fix |
|---|---|---|---|
| `default_body_home_overload_does_not_capture_impl_module_name` | `th.cl`: the overloaded `pick` (`Int` returns its argument, `String` returns 0) and `HomeDefault`. `main.cl`: imports `HomeDefault`, `req`, `choose`, not `pick`; the impl with `req` only; its own `(defn pick [:primitives/Int x] 73)`; yields `(add-i64 (pick 1) (choose 1))` | 74: the local `pick` gives 73 and the inherited default, through the home's, gives 1. No diagnostic | the local call reads the home's: 2, or a refusal (review predicts exit 1 for `(pick 1)` alone) |
| twin `…_in_either_form_order` | the same, with the local `pick` and its use placed before the `impl` | 74 | may pass: the capture needs the default checked first. Report which order fails if `test` reaches it before the fix |
| twin `…_plain_helper` | the home's `pick` is the single generic `(defn pick [x] x)` | 74 | expected green: the finding is of the overload queue only. It bounds the fault |
| control `default_body_impl_module_name_without_inherited_default` | the impl overrides `choose` with `(defn choose [x] 1)`, so the default is never instantiated | 74 | green |
| negative `default_body_impl_module_calls_unimported_home_name_neg` | `main.cl` defines no `pick`, does not import it, and calls `(pick 1)` beside the inherited default | refused: an undefined name `pick`, located at the call in `main.cl` | may be accepted, by the same entry |

- **The sum separates the readings.** 74 needs both calls right; 2 is
  capture by the home; 146 is the default reading the local one, the
  inverse fault that rows 4 and 5 of §19.22 hold.
- **Regression cells, no defect line,** as §19.23's. If one is written
  before the fix: `class=wrong-scope-lookup
  locus=crates/cranelisp-typecheck/src/infer.rs found=S127 owner=/dev`.
- **Asserted, not measured, as an e2e instrument** unless `test` or `dev`
  sees the first cell red against the unfixed tree. `dev` states its
  module test's red-first result; that is the proof at the seam.

**Wave 4 adequacy follows this fix.** Inputs: run 32 and the run after
this fix; §19.22 to §19.25 delivered; a red-first statement for each of
the seven findings (three of part A, three of part B, this one); the
reference list re-derived.

### 19.26 After §19.25: one unattributed failure, and the recursive home overload

From `test`'s delivery on 2026-12-09: 9,564 run, 65 failed; 56 carried, 8
sandbox-only, one below. Read from the logs; `qa` ran nothing.

**§19.25 is accepted: 15 cells green, asserted and not measured.** None
was seen red. `dev`'s module test is the red-first proof.

**`concurrency_fanout_web::web_server_fans_out_concurrent_requests_overlap`
is not attributed. One observation each way is all there is.**

- **Seen.** Green in run 34's full run, 0.31 s. Red once, run with five
  other tests outside the sandbox: four concurrent requests took 2.83 s,
  one request alone about 0.10 s. The cell was not red in runs 21 to 29.
- **It is not the fault its message names.** A serve loop that failed to
  fan out would take about 0.41 s, four requests in turn. 2.83 s is seven
  times that: something stalled for over two seconds. The clause is a
  ratio and cannot tell a stall from serialisation.
- **It is not shown to be load either.** It failed in a six-test run, not
  under the suite. So this is not `process_resource_failures`' case, and
  a serial group is not allocated: it would hide a stall.
- **Two candidates, neither credited.** A slow first batch on a cold
  machine; or a lost wake-up in the runtime, which would be a product
  defect older or newer than this sprint. Nothing in wave 4's change-set
  (typecheck and frontend) touches the serve loop, which argues against
  a regression from this sprint and does not prove it.
- **The discriminator, for `test`, before any routing:** the cell alone,
  ten times, on the present tree, outside the sandbox; and the same with
  the per-request times printed. Zero in ten: recorded here as a one-off,
  falsified by any later red. One or more: a product intake to
  `dev`(`src/`), wave 5's runtime work, with the timings as the repro,
  and ACT-1127 named as a possible relative. If one request of the four
  carries the whole delay, it is a stall and not load.
- **One change to the cell, either way:** its failure message prints each
  request's time and says "stalled" when the wall exceeds the serial
  estimate, so the next red says which fault it is.

**The recursive home overload: cells for `test`, after `dev`(typecheck).**
From the re-review, static. During an imported recheck the scoped key
admits the home's overload, and the same-instantiation recursion branch
records the instance against the current module while the instance lives
in the writing one. §8.6 and §3.5. `--run`, `--link` and REPL; no
prelude; in `tests/spec_08_modules.rs` with the 1075 cells.

| Cell | Fixture | Requires | Before the fix |
|---|---|---|---|
| `qualified_call_to_recursive_generic_overload_in_another_module` | `th.cl`: `loop` with two signatures, `[x]` returning `x`, and `[n x]` that calls `(loop (sub-i64 n 1) x)` while `n` is above 0 and `(loop x)` at 0, `x` unannotated. `user` yields `(th/loop 1 73)` | 73; no diagnostic | review predicts a refusal or an unresolved instance (static) |
| twin `…_imported_bare` | the same, `loop` imported and called bare | 73 | — |
| twin `…_two_instantiations` | `user` calls it at `Int` and at `String` and uses both results | both values | bounds a fault keyed on the first instance |
| control `qualified_call_to_nonrecursive_generic_overload_in_another_module` | `[n x]` calls `(loop x)` only: no self-call at its own signature | 73 | green expected: the branch is not reached |
| control `recursive_generic_overload_called_in_its_own_module` | the call made inside `th`, exported as a plain function `user` calls | 73 | green expected: current and writing module agree |

- **Regression cells, no defect line.** If one is written before the
  fix: `class=wrong-scope-lookup
  locus=crates/cranelisp-typecheck/src/infer.rs found=S127 owner=/dev`.
- **`loop` may be reserved.** `test` renames the function if the reader
  refuses it and says so.
- **Asserted, not measured,** unless the first cell is seen red.

**Wave 4 adequacy follows `dev`'s report on this fix.** Inputs as §19.25
lists, now eight findings, with the overlap cell's ten runs.

### 19.27 Wave 4 adequacy

Judged 2026-12-09 on run 35 (9,565 run, 56 failed), `test`'s run after
§19.26 (9,580 run; the same 56, and 9 that fail only inside the sandbox),
the role reports, and §19.19 to §19.26. `qa` ran nothing. Nothing is
committed.

**Wave 4 is adequate, with residuals. Nothing here blocks the advance to
wave 5.**

**The 56, re-derived against wave 3's close list of 158.** 136 of the 158
are green. Each remaining red was read in run 35's log.

| Reds | Count | Traces to | Where it goes |
|---|---|---|---|
| `s127_impl_fixed` | 10 | condition 55; the first cell stops at the frontend's refusal of the bracketed head | carried out of S127: the user's S127-Q2 ruling scribed decisions 1–3 and carried the build. Known-defect guards |
| `s127_call_identity` | 5 | the keyed call | wave 5, backend. One, `s127_host_import_named_like_unit_function_repl`, ends in "stack exhausted": `qa` has not checked that this is the face it was written for. `dev`(backend) says so when it flips |
| `s124_print_balance_*` | 4 | defect 1018 | wave 5, platform |
| `citation_drift`, `public_api_relocations` | 2 | the two documents findings; the baselines | wave 5 for the stale link in the stdlib plan, `audit` for its citation, and wave 6's regeneration |
| stdlib `testing.runner` and `discover-tests` | 30 | group 1 of §19.5. 27 show the diagnostic; `exemplar_web`'s two server cells and `wave6_run_tests_batched_html_completes_without_crash` do not print it and are taken as the same cause, unverified. One of the 30, `sudoku_warm_serial_solve_retains_nothing`, was on the list for its own defect and is now hidden behind this one | with the user since wave 3 |
| three shrinking cells | 3 | held on the user's §9.6.1 and §9.12.1 ruling (§19.17) | with the user |
| `module_capacity_diagnostic_*` | 2 | §19.19, grade D | next sprint; ACT-1128 carries the cap question |

- **No red is untraced.** The 22 list names and the 34 others sum to 56.
- **The count of 30 is larger than wave 3's 27 plus 2** because of the
  hidden list cell. A fix of group 1 must show that cell's own state.

**The evidence deltas.**

| Section | State |
|---|---|
| §19.19 duplicate-impl cells, distinct-pair control, serial group | delivered, green. The capacity cell is red as allocated |
| §19.20, §19.21 row SH-1 | adequate on three surfaces, as recorded. The cross-module restore row is still wanted from `dev`(`src/`) and waits on the ruling below |
| §19.22 | delivered. Default-body and method-free defects fixed in the wave: their cells are green |
| §19.23 to §19.26 | delivered, green |

**How each fix is graded.** Eleven findings closed in the wave: part A's
three, part B's three, the default-body defect, its capture, the recursion
owner, the method-free impl, and TE-1.

- **Measured at the seam.** `dev` reports a red-first module test for
  each, and three planted faults caught for the recursion fix. `qa` read
  the statements, not the runs.
- **Measured end to end** for the two with reds before the fix: the
  default-body cells and the method-free pair were seen red in §19.22 and
  §19.23 and are green.
- **Asserted end to end** for the rest. The e2e cells of §19.23 to
  §19.26 were written after their fixes and never seen red. Falsifier:
  reverting a fix leaves its e2e cell green. Named debt, not a blocker:
  the module tests hold the proof.
- **TE-1** is `arch`'s and review's: 19 baseline lines removed, inside
  the approved batch. Wave 6 compares the regenerated baseline.

**Residuals.**

| Residual | Grade | Authority | Blocks the advance |
|---|---|---|---|
| Operator dispatch about three times slower after 1103 (`dev`'s measurement; `qa` has none) | C, a cost | `arch`: [performance backlog §6](../../design/arch/backlog/performance.md#6--trait-method-dispatch-to-a-primitives-impl), a constant factor with a re-entry trigger, ruled not a matter for the user. `qa`'s duplicate filing, ACT-1130, is deleted | no |
| The overlap cell's one stall: 0 red in 10 alone, 101 to 106 ms | unattributed one-off | `qa`; falsified by any later red, which goes to `dev`(`src/`) as a product intake | no |
| Nine cells red only inside the sandbox (reactor, web poll, launch) | environment | `test` states them with each run. Not product evidence either way | no |
| A second impl of one pair from another module (§19.21) | a question | `spec` and the user. The observer is in | no |
| An unresolved trailing type reads as a default body | usability | ACT-1129, `spec` | no |
| Where a default body's names resolve is unstated in §7.1.5 | wording | `spec`. The build and the cells take the home module | no |
| The e2e cells of §19.23 to §19.26 asserted, not measured | debt | `qa`, above | no |
| The annotation band is not re-marked for wave 4 | owed | `qa`, its own dispatch: the rows that name 1071, 1073, 1074, 1075, 1076, 1080, 1082, 1097, 1103, T-0985, ACT-0985 items 1–3 and condition 54 still read nonconforming | no; before wave 4 is committed if the band is to be true at that commit |
| Carried from wave 3: group 1, the three held cells, ACT-1127, ACT-1128, the marshal releaser | as §19.18 | as §19.18 | no |

**What wave 4 leaves.**

- **Wave 5:** the five call-identity cells and §13.5's unit and
  cache-restore cells (backend); the four print-balance cells (platform);
  the marshal releaser (intrinsics, then `src/`); the stale link
  (`stdlib/`); any later red of the overlap cell.
- **Wave 6:** the fresh full run and the settling judgement; the baseline
  regeneration against the approved batches with TE-1; ACT-1124; `qa`'s
  disposition of every focus-band filing; the condition 55 guards and the
  capacity cells recorded as carried.
- **With the user, none blocking wave 5:** group 1; §9.6.1 against
  §9.12.1; the cross-module impl; ACT-1129's warning.
- **With `audit`:** [typecheck audit, S124](https://github.com/alilee/cranelisp/blob/8d983bae5a32e83c7ca6ebcd6a53cee92ad86854/audits/cranelisp-typecheck-s124.md#L216), line 216.

### 19.28 The annotation band re-marked for wave 4

Done 2026-12-09, against run 35's per-cell results; nothing run. Band
only: no requirement prose was edited.

| Row | Was | Now |
|---|---|---|
| Spec §3.1 heading | partial, three cells failing (1097) | Tested+Neg, with §19.22's replacement cells |
| Spec §3.5.2 heading | partial, condition 54 allocated | Tested+Neg, with the generalisation and dependency cells of §19.23 |
| Spec §5 forward-reference row | partial, later-declared types refused | Tested |
| Spec §5.4.5 duplicate-impl row | nonconforming | Tested+Neg |
| Spec §7.1 discrimination paragraph | not re-assessed | Tested for the trailing-name rule; condition 55 still nonconforming |
| Spec §7.1.5 heading | undefined-name rule "by hand" | cells cited, with the default-body and method-free cells. Still partial on condition 55 |
| Spec §7.2 result-only constructor row | nonconforming | Tested+Neg |
| Spec §7.4.2a heading | not re-assessed | 1103 and 1076 cells cited. Still partial: selection among admitted same-named methods is untested |
| Spec §8.6.5 heading | named a superseded cell | corrected. Still partial |
| Spec §8.8.3 row | six cells failing (1103) | Tested for that clause. Still partial on ACT-1108 and ACT-1109 |
| Spec §9 impl-before-type row | nonconforming | Tested |

**Seven rows were stale from before wave 4 and are corrected with it.**
REPL §4's three candidate-listing rows and appendix C §C.2.4's `Vec` row
turned green in wave 3 and were missed then. Spec §5.1.2's cross-arity
cell, §8.3.11's selective-member and mixed-glob cells (ACT-1055,
ACT-1056) and §9.2.3's cells (ACT-1057) were green before S127's wave 3
entry; `qa` has not dated the turn.

**Not changed.**

- About 25 rows say condition 55's cells "are allocated". They are
  written and red, and carried. Wave 6's ACT-1124 moves these marks.
- Appendix D cites cells in prose. It is not band.
- 1071, 1073, 1074, 1075, 1080 and 1082 are named in no band row: their
  cells guard rows already marked Tested. No re-mark is owed for them.

### 19.29 Two predictions from `design`(typecheck), as probes

From `design`(typecheck)'s reading of the wave 4 source, 2026-12-09.
Neither is run. For `test`, with its next dispatch; `--run` and REPL (one
`begin` at the REPL); no prelude; in `tests/spec_03_types.rs` with the
condition 54 cells. Each probe is written to its spec outcome and
reported red or green: `test` adds no defect line, `qa` attributes.

**1. An impl body and a definition use one generic helper at two types.**
Spec §3.5.2 (condition 54): a definition is generalised before its users
wherever it is written. The prediction is that impl bodies are checked
before every definition body, so the impl pins the helper.

| Cell | Fixture | Requires by the spec |
|---|---|---|
| `impl_body_and_definition_use_generic_helper_at_two_types` | `(deftrait T (f [x] primitives/Int))`; `(impl T primitives/Int (defn f [x] (id x)))`; `(defn g [] (id 1.5))`; `(defn id [x] x)`; `main` uses `(f 41)` and `(g)` | accepted; `f` gives 41 |
| twin `…_helper_first` | `id` written before the impl | accepted |
| twin `two_impl_bodies_use_generic_helper_at_two_types` | no `g`; a second impl for `primitives/Bool` whose `f` calls `(id x)` and returns a constant | accepted; each dispatches |
| control: none new | the program without the impl is `helper_after_users_generalised`, green | — |
| control `impl_body_uses_generic_helper_from_an_earlier_cluster` | REPL only: `id` entered in its own turn, then the impl and `g` | accepted. Green expected: the helper's scheme is already general |

**How it is attributed.**

- All green: the prediction is wrong for this shape. `design`(typecheck)
  corrects its document or names the shape that fails.
- The first red, with a mismatch between `Int` and `Float`: a defect
  against §3.5.2, `class=wrong-reject`, provisional locus
  `crates/cranelisp-typecheck/src/program/body.rs`. Provisional owner
  `dev`(typecheck), **after `design`(typecheck) states the order**: the
  fix moves when impl bodies are checked, which is a design decision
  before it is a code change.
- The twins place it. `…_helper_first` green and the first red: the
  written order matters, so it is the dependency order that omits impl
  bodies. The two-impl twin red: impl bodies pin the helper among
  themselves, with no definition involved. The earlier-cluster control
  red: the fault is not generalisation at all, and `qa` re-reads.
- Red with any other diagnostic is a fixture fault until shown otherwise.

**2. A declared bound pinned through a recursive group.** Spec §3.9.2: an
annotated parameter is restricted to types that implement the trait. The
design names this route and says no cell pins it
(`design/typecheck/typecheck.md` §9.2.1).

| Cell | Fixture | Requires by the spec |
|---|---|---|
| `declared_bound_pinned_through_recursive_group_without_impl_neg` | `(deftrait Ts (ts [x] primitives/Int))`, an impl for `primitives/Int` only; `(defn p [:Ts x n] (if (primitives/eq-i64 n 0) (ts x) (q n)))` and `(defn q [n] (p true (primitives/sub-i64 n 1)))`: `q` gives `p`'s bounded parameter `Bool` from inside the group | refused; the diagnostic names `Ts` and `primitives/Bool` and is located in the group, not at a later caller |
| positive `declared_bound_pinned_through_recursive_group_with_impl` | `q` passes `7` | accepted; `(p 1 3)` yields the impl's value |
| control `declared_bound_same_argument_outside_the_group_neg` | `p` does not call `q`, so `q` is a later binding group | refused at the call in `q`, as today |

**How it is attributed.**

- The negative refused as required: the route is measured, and
  `design`(typecheck) cites the cell in §9.2.1. `dev`(typecheck) then
  states, or `test` shows by a planted fault, that discarding the
  declared-bound check turns it red; without that it is asserted.
- The negative accepted, or failing later at codegen: a defect against
  §3.9.2, `class=wrong-accept` (or `check-gate-leak` if codegen reports
  it), provisional locus
  `crates/cranelisp-typecheck/src/program/finalize.rs`, owner
  `dev`(typecheck). The control separates it: green control and red
  subject is the group route alone.
- The positive red: the group over-rejects, a separate `wrong-reject`.
- `test` adjusts the primitive names to ones that exist and says so.

**ACT-1104's typecheck half needs no new cell.** Giving `Vec` its type
parameters and deleting the carve-out in `resolve.rs` is held by seven
green cells in `tests/spec_07_traits.rs`: `s124_vec_impl_*` (concrete,
polymorphic, the `Option` control, the bare-constructor refusal) and
`s124_vec_functor_*` (the subject and two controls). `dev` reports the
module test at the seam. Appendix C §C.2.4's band said the functor cell
did not exist; corrected with this entry.

### 19.30 Probe results of §19.29, and the backend's adequacy

From `test`'s delivery and `dev`(backend)'s report, 2026-12-09: 9,612 run;
66 failed inside the sandbox, of which 51 are the backend run's set, six
are the probes below and nine fail only in the sandbox. Read from the
logs and sources; `qa` ran nothing.

**Probe 1 is a defect against spec §3.5.2. Six cells red, on their
clause.**

- **Seen.** An impl body and a definition that use one generic helper at
  `Int` and `Float` are refused with a mismatch between the two, with the
  helper written last or first. Two impl bodies at `Int` and `Bool` are
  refused the same way. With the helper entered in an earlier REPL turn
  the program is accepted. Without the impl it is accepted
  (`helper_after_users_generalised`).
- **What the controls show.** Written order does not matter, so this is
  not the dependency order missing an edge. Impl bodies pin the helper
  among themselves, with no definition involved. A helper generalised in
  an earlier cluster is unaffected. So within one cluster a helper is not
  general when impl bodies are checked. That is `design`(typecheck)'s
  predicted mechanism, and it is supported by three controls; it is
  confirmed when `dev`'s red-first module test fails on that order.
- **Routing.** `class=wrong-reject
  locus=crates/cranelisp-typecheck/src/program/body.rs found=S127
  owner=/dev`, locus provisional. `design`(typecheck) states the order
  first; then `dev`(typecheck). `test` adds the line to the six cells.
- **Grade B, fixed in S127.** A file is one cluster, so a generic helper
  shared by two impls, or by an impl and a function, does not compile,
  and a file has no earlier cluster to move it to. It is condition 54's
  own rule on the sprint's focus module, so it is scheduled, not carried.
- **Not known: whether it is older than S127.** `dev` builds the
  `…_helper_first` fixture at HEAD and says. If HEAD accepts it, wave 4
  introduced it. Either answer leaves it in this sprint.

**Probe 2: three cells green, the route asserted until its detection
proof.** A declared bound pinned from inside a recursive group is refused
naming the trait and the type; with an impl it is accepted; from outside
the group it is refused at the call. `dev`(typecheck) owes the statement
that discarding the declared-bound check turns the first cell red. Until
then `design`(typecheck) cites the cell as evidence, not as a measured
grade.

**Three reactor tests fail only inside the sandbox,** on the 30-second
backstop, and were among the nine sandbox-only failures of §19.27. No
change since touches the reactor. Taken as environment; `test` runs the
three outside the sandbox on this tree with its next dispatch, and a red
there is a product intake to `dev`(intrinsics).

**The backend's change-set (compile-to-module design §19) is adequate.**

| Evidence | State |
|---|---|
| §13.1 C-KEYED-CALL, four cells and the clause detection cell | green; were red at §13.8, turned in wave 4 with 1075's reader |
| §13.2 C-IMPORT-NAME, five subjects with three renamed controls and a REPL control | green in this run; red in run 35 on the faces §13.8 recorded, including "stack exhausted" for the host-import subject. Measured end to end |
| §13.5 restore under the reserved spelling | `crates/cranelisp-backend/src/cache/tests.rs::cache_restore_publishes_every_target_under_the_reserved_spelling`, red-first in `dev`'s record |
| §13.5 a target the object lacks | the backend omits it: `crates/cranelisp-backend/src/cache/tests.rs::cache_restore_omits_a_target_the_object_does_not_define`. The binary raises the load error before any slot is written: `wire_slots`, with its module test in `src/worker/tests.rs` |
| §13.5 the falsifier of "no correct program reaches the tail" | not refuted: the backend run's 51 reds are run 35's 56 less the five subjects; no cell is newly red |
| Detection | `dev`'s red-first record shows the keyed-miss, import-capture, wrapper-arity and restore tests failing before the change; four planted faults caught. Review clean |

- **§13.5's wording was `qa`'s error,** corrected in place above. The
  design divides the work: the backend reports what the object defines,
  and the binary decides that an absence is fatal. `dev`'s tests assert
  that division. Both halves have an executing test.
- **§13.6's residuals stand:** the platform direct-extern import and the
  lambda spelling are unprobed. The `--link` leg is now green.

**The band.** No row in `spec/` or `repl/` named the §13.1 or §13.2 cells
as failing, so nothing is re-marked. Their rules have no row of their
own: spec §5.1 and §4.6 do not state in words that a unit function may be
spelled like a host or intrinsic name. The cells trace to those sections
by `// spec:`. A sentence is `spec`'s to add; `qa` marks it when it
exists.

**Run state after the backend:** 51 product reds, plus the six of probe
1. Of the 51: 10 condition 55, 4 print-balance (platform, wave 5), 2
checkpoint, 30 group 1, 3 held, 2 capacity.

### 19.31 The declared-bound cells did not detect; the fixture changes

From `dev`(typecheck), 2026-12-09, with ACT-1104's typecheck half done
(two red-first module tests; the seven `s124_vec_*` cells green; run 36,
57 real failures, none new). Read from the report; `qa` ran nothing.

**`qa`'s §19.29 fixture was wrong, and the detection proof showed it.**
With `check_declared_bounds` discarded, both
`declared_bound_pinned_through_recursive_group_without_impl_neg` cells
stayed green. `p`'s body called `(ts x)`, so the trait call was refused
at `Bool` with the same words and place whether or not the declared
bound was checked. The cell measured dispatch, not the bound.

**The discriminating program is `dev`'s:** `p`'s body does not use the
trait. `(defn p [:Ts x n] (if (eq-i64 n 0) 0 (q n)))` with
`(defn q [n] (p true (sub-i64 n 1)))`. With the check it is refused: "no
impl of trait Ts for type primitives/Bool (declared bound of parameter
`x` of `p`)". With the check discarded it is accepted and exits 0. `dev`
holds it as a module test.

**`test` changes the cells to this variant.** The e2e is still wanted:
the fault is a silent acceptance of an ill-typed program, visible from
outside.

| Cell | Change | Requires |
|---|---|---|
| `declared_bound_pinned_through_recursive_group_without_impl_neg`, `_repl` | `p`'s body no longer calls `ts`: the fixture above, with a `main` that would exit 0 | refused; the diagnostic names `Ts` and `primitives/Bool` **and says the bound is declared on `p`'s parameter `x`**; no codegen error; `--run` exits 1 |
| `declared_bound_pinned_through_recursive_group_with_impl`, `_repl` | the same body, `q` passing `7` | accepted; `(p 1 3)` yields 0 |
| `declared_bound_same_argument_outside_the_group_neg`, `_repl` | the same body; `p` does not call `q` | refused at the call in `q`. This leg is the mint's, not the check's: it stays as the control and proves nothing about the check |
| new `declared_bound_body_uses_the_trait_refused_either_way_neg` | §19.29's first fixture, kept under a truthful name | refused naming `Ts` and `Bool`. Not a detector of the declared-bound check, and its comment says so |

- **The words "declared bound of parameter" are the discriminator at the
  e2e seam:** only the check produces them. A cell that asks for the
  trait and the type alone passes on any refusal.
- **Grade of the route after this:** measured at the module seam by
  `dev`'s plant, and at the e2e seam once `test` reports the changed
  subject green. `qa` accepts `dev`'s plant result for the e2e fixture,
  since the program is the same; no second plant is asked.
- **`design`(typecheck)** cites the changed cell in typecheck design
  §9.2.1 only after it is delivered.

**`test`'s next dispatch, whole:**

1. The fixture change above.
2. The defect line on probe 1's six cells (§19.30). If `dev`'s fix
   lands first and they are green, the line carries `fixed=S127`.
3. The three reactor tests outside the sandbox, on the present tree.

**ACT-1104's typecheck half is accepted** on the evidence named: §19.29
asked for no new cell.

### 19.32 Acceptance of §19.31, and cells for the ordering review

From `test`'s delivery and the review of impl-as-dependency-node,
2026-12-09. Read from the reports; `qa` ran nothing.

**§19.31 is accepted.**

- **The declared-bound route is measured at both seams.** The changed
  subject is green in both modes and asks for the words only the check
  produces; `dev`'s plant, on the same program, turned it to a silent
  acceptance.
- **Probe 1 is closed.** The six helper cells were red in §19.30 and are
  green with `fixed=S127`: measured end to end.
- **The reactor trio passes outside the sandbox.** Environment, as taken.
- **Run state:** 51 product reds, run 38's set, and nine sandbox-only.

**Finding 1 needs e2e cells: a renamed method loses its edge to the
impl.** A user-visible wrong outcome that depends on where a caller is
written. Spec §3.5.2 and §8.3 (a renamed import is the same
declaration). For `test`, after `dev`(typecheck)'s fix; `--run` and REPL
(one `begin`); no prelude; in `tests/spec_03_types.rs` with the
condition 54 cells.

| Cell | Fixture | Requires | Before the fix |
|---|---|---|---|
| `renamed_method_import_caller_before_impl` | `defs.cl` declares trait `Defaults` with method `value`. The user file imports it as `(import [defs [(Defaults.value v)]])`, then a caller `(defn c [] (v 0))` with no annotation, then `(impl defs/Defaults primitives/Int (defn value [x] …))`; `main` uses `(c)` | accepted; `(c)` yields the impl's value | review, static: the caller's result is left unsettled. `test` records the face if it reaches the cell first |
| twin `renamed_method_reexport_caller_before_impl` | a middle module re-exports the method under `v`; the user file imports `v` from it | the same | the same |
| control `unrenamed_method_import_caller_before_impl` | the import keeps `value`; the caller writes `(value 0)` | accepted | green: review says the edge holds |
| control `renamed_method_import_impl_before_caller` | the first fixture with the impl written first | accepted | green expected: the order hides the lost edge |
| control `trait_alias_method_import_caller_before_impl` | the trait or module is aliased and the method keeps its name | accepted | green: review says this works |

- **The first control pair is the discriminator.** Renamed and red, with
  unrenamed green and impl-first green, is the lost edge. Any other
  pattern is a different fault and comes back to `qa`.
- **Regression cells, no defect line,** as §19.23's; if written before
  the fix, `class=wrong-reject
  locus=crates/cranelisp-typecheck/src/program/order.rs found=S127
  owner=/dev`. Asserted until one is seen red.
- **`test` settles the method's signature** so that the caller's result
  is fixed only by the impl, and reports it.

**Finding 2 needs no e2e cell: the module test is its seam.** Two impl
forms with equal spans arise only when separately parsed forms are
assembled into one input. Review found no source route to it: files give
distinct offsets and expansion mints fresh spans. An e2e cell could not
build the fault.

- **Its grade is asserted with a falsifier:** that no user route yields
  two impls of one span. One guard keeps the nearest reachable shape
  honest, green expected, for `test` in the same dispatch:
  `macro_emitted_impl_pair_keeps_each_impls_own_dependencies`: one macro
  call emits two impls of one trait, for `primitives/Int` and
  `primitives/Bool`, each calling a generic helper at its own type, with
  the helper written after; accepted and each dispatches. Red there
  falsifies "expansion mints fresh spans" and is finding 2 reached from
  source.
- **Structural is the better grade,** and it is `dev`'s fix as review
  asks it: occurrence identity that does not rest on a span.

**Finding 3** is a comment. No evidence.

**Adequacy of this typecheck work follows the finding-scoped re-review.**
Inputs: the run after `dev`'s fix; this section delivered; `dev`'s
red-first statement for findings 1 and 2; and review's two conservative
residuals, which reject and never mis-accept. `qa` records those two as
residuals with their faces: an imported default's name collision, and
shared method names, can merge groups and refuse a program that §3.5.2
admits.

### 19.33 Acceptance of §19.32, and cells for the dotted-member edge

From `test`'s delivery and the finding-scoped re-review, 2026-12-09. Read
from the reports; `qa` ran nothing.

**§19.32 is accepted: twelve cells green, asserted and not measured.**
None was seen red; `dev`'s module tests hold the red-first proof for
findings 1 and 2. Run state: run 39's 51 product reds, nine sandbox-only.

**The new finding: ordering resolves a spelling differently from
inference.** With `defs` declaring `(deftrait Defaults (value [self] 17))`,
a consumer that imports only `Defaults`, writes
`(defn main [] (Defaults.value 0))` and then
`(impl defs/Defaults primitives/Int)`, gets no edge from `main` to the
impl. A renamed parent fails the same way. Review reports it as a
regression against run 36. Spec §3.5.2, §7.4.2a and §8.3. Owner
`dev`(typecheck), fixing by sharing inference's resolution.

For `test`, after the fix; `--run`, `--link` and REPL (one `begin`); no
prelude; in `tests/spec_03_types.rs` with §19.32's cells.

| Cell | Fixture | Requires | Before the fix |
|---|---|---|---|
| `dotted_method_call_before_impl` | as above: only `Defaults` imported; the caller writes `(Defaults.value 0)` before the method-free impl | accepted; yields 17 | review, static: no edge. `test` records the face if it reaches the cell first |
| twin `dotted_method_call_through_renamed_parent_before_impl` | the trait imported under another name, `(import [defs [(Defaults D)]])`; the caller writes `(D.value 0)` | 17 | the same |
| twin `dotted_method_call_through_module_qualifier_before_impl` | no import; the caller writes `(defs/Defaults.value 0)` | 17 | not reviewed; it is the third way to spell the same method |
| twin `dotted_method_call_before_overriding_impl` | the impl defines `value` to return 23 | 23 | bounds the fault to the inherited default, or shows it is the edge |
| control `dotted_method_call_after_impl` | the first fixture with the impl written first | 17 | green expected |
| control `bare_method_call_before_impl` | `value` imported by name; the caller writes `(value 0)` | 17 | green: §19.32's edge |
| negative `dotted_method_call_with_no_impl_neg` | the first fixture with no impl | refused: no impl of `Defaults` for `primitives/Int`, located at the call | guards a fix that settles the call by assuming an impl |

- **The spellings are the matrix:** bare, renamed (§19.32), dotted,
  dotted through a renamed parent, module-qualified dotted; each against
  caller-first and impl-first. A cell per spelling is what forces one
  resolution path, which is the fix review asked for.
- **Regression cells, no defect line.** If written before the fix:
  `class=resolver-mirror
  locus=crates/cranelisp-typecheck/src/program/order.rs found=S127
  owner=/dev`: two resolution paths for one spelling disagree.
- **Asserted until one is seen red.** Because this one is a regression
  inside the sprint, `qa` asks `dev` for more than a module test's
  red-first: the first cell's fixture run against the unfixed tree, with
  its output, in `dev`'s report. That makes the e2e cell measured.

**Adequacy of the impl-node ordering change follows this round.** Review's
allowance is spent, so the judgement rests on: the run after the fix
against run 39's 51; §19.29 to §19.33 delivered; `dev`'s red-first
statements for the helper defect, findings 1 and 2 and this one; whether
the fix removed the second matcher, which `qa` reads in source since no
re-review will; and the two conservative residuals.

### 19.34 Adequacy of the impl-node ordering change

Judged 2026-12-09 on run 40 (9,636 run, 51 failed), `test`'s run after
§19.33 (the same 51, nine sandbox-only), the role reports, and
`crates/cranelisp-typecheck/src/program/order.rs`, `program/register.rs`
and `checker.rs` read in source. `qa` ran nothing. Nothing is committed.

**The change is adequate, with residuals.** Scope: §19.29 to §19.33.

| Step | Evidence | Grade |
|---|---|---|
| Impl bodies and definitions sharing a generic helper (condition 54) | six cells red in §19.30, green since §19.31 with `fixed=S127` | measured end to end |
| "Impl bodies checked last", the first design | refuted before it landed, by the design's own measurement; replaced by impls as nodes of the dependency order | — |
| Order finding 1: a renamed method import or re-export | `dev`'s red-first module test; ten e2e cells of §19.32 | measured at the seam, asserted end to end |
| Order finding 2: equal spans | `dev`'s module test; one green guard on the nearest reachable shape | measured at the seam. No source route is known; falsifier in §19.32 |
| The dotted-member regression | `dev` planted the old code: `Defaults.value` and `D.value` were refused as an ambiguous `main`, and give 17 now. Seven cells of §19.33 green in three modes; the negative refused at the call | measured end to end for the two dotted spellings; the module-qualified spelling gave 17 before and after, so its cell is a guard |
| ACT-1104's typecheck half | two red-first module tests; seven `s124_vec_*` cells green | measured at the seam |
| The declared-bound route through a recursive group | `dev`'s plant turns the changed subject into a silent acceptance; the cell asks for the words only the check produces | measured at both seams |

**One matcher for methods, read in source.** The order takes its method
edges only from the closure `body_order` builds in `program/register.rs`,
which calls `free_value_terminals`, the entry `infer_var` uses; dotted
spellings pass through `dotted_member_identity` inside it. `order.rs`
compares no method name itself, and the order's module tests call
`body_order`, not a helper of their own. `dev`'s statement holds.

- **What remains by spelling:** the edge to a cluster's own *definition*
  is still a lookup of the bare name, or the name behind the module's own
  qualifier, in `order.rs`. It is not a second method matcher. It can add
  an edge to a namesake and cannot lose one unless a module reaches its
  own definition by a third spelling; `qa` knows of none. Asserted, with
  that as its falsifier.

**No regression in the suite.** Run 40's 51 are run 39's: 10 condition 55,
4 print-balance, 2 checkpoint, 30 group 1, 3 held, 2 capacity. The reactor
trio's sandbox failure is explained by `test`'s `send` probe: the sandbox
refuses the call.

**Residuals.**

| Residual | Face | Authority | Blocks |
|---|---|---|---|
| Conservative grouping: an imported default's name collides with a cluster name | two independent definitions fall in one group and a program §3.5.2 admits is refused. Never a mis-acceptance | `design`(typecheck) records it as a lead; `qa` allocates a cell when a program shows it | no |
| Conservative grouping: two traits share a method name | the same face | the same | no |
| The definition edge is by spelling | above | `dev`(typecheck), with the next change to `order.rs` | no |
| E2e cells asserted, not measured: §19.32's twelve, and the module-qualified and control cells of §19.33 | a reverted fix could leave them green | `qa`. `dev`'s module tests hold the proof | no |
| A regression entered and left inside this change (the dotted member; a gap-clearing regression `dev` caught) | the change is larger than its review coverage: review's allowance ended one round before the last fix | `qa` read the last fix's single-matcher claim in source and nothing else of it. Wave 6's fresh run is the remaining check | no |
| The band | the condition 54 rows are marked Tested (§19.28); the cells of §19.29 to §19.33 are not yet cited on §3.5.2, §3.9.2 and §7.4.2a | `qa`, with wave 6's re-mark | no |

**For the coordinator.** The last fix was not reviewed. If the sprint has
an allowance left anywhere, `checker.rs::free_value_terminals` and its
two callers are where to spend it.

### 19.35 Deep release through drop glue, and the intrinsics depth rows

From `arch`'s ruling and `design`(intrinsics)'s evidence section,
2026-12-09. Read only; nothing run. For `test`'s next dispatch.

**1. Intake: a deep value released through generated drop functions.**
`design/backend/transitive-drop-glue.md` promises release "at any finite
depth" (safety register row R15). `arch` reads the generated drop
functions as recursing once per level, so a long list would exhaust the
stack when released. Unprobed; older than S127; a process death with the
exhaustion report, not corruption.

| Cell | Fixture | Requires | Expected |
|---|---|---|---|
| `long_list_release_does_not_exhaust_the_stack`, `--run` and `--link`, in `tests/spec_12_runtime.rs` | no prelude. `(deftype L Nil (Cons [:primitives/Int h :L t]))`; a tail-recursive builder of 1,000,000 cells, so the program's own recursion is bounded; `main` reads the head, lets the list go and exits 42 | exit 42; the output holds no `stack exhausted` | red, if `arch` is right |
| control `short_list_release` | the same at 1,000 cells | exit 42 | green |
| control `long_flat_vec_release` | a `Vec` of 1,000,000 `Int`s built and released | exit 42 | green: size is not the cause, depth is |
| control `long_list_built_and_kept` | the 1,000,000-cell list is still referenced when `main` returns its code, if the program can arrange that the process exits without releasing it; otherwise `test` omits it and says so | exit 42 | green: building is not the cause, releasing is |

- **Two controls make it a mechanism, not a symptom.** Red subject with
  both green is depth at release. A red flat `Vec` is a different fault
  and comes back to `qa`.
- **`test` reports the smallest failing size** among 10^4, 10^5 and 10^6,
  per mode, in the cell's comment. The modes may differ: the stacks do.
- **Defect line, if red:** `class=value-depth-stack-exhaustion
  locus=crates/cranelisp-backend/src found=S127 owner=/dev`, locus
  provisional. The class is new; its row is added to
  the test guidance's vocabulary with this entry. Cite the runtime
  chapter's error-message rule for the report and
  the design invariant for the promise: the specification states no depth
  limit on a value, which is the clause the cell stands on.
- **Grade B, carried.** An ordinary data structure kills the process,
  with a diagnostic and no corruption. Outside S127's fix scope by
  `arch`'s ruling, so the failing cell is the record and no action is
  filed.
- **If it is green at 10^6:** `test` tries 10^7 once. Green there too,
  `qa` files one action against `design`(backend) with the trigger "a
  released value deep enough to exhaust a thread's stack", and the cells
  stay as guards.
- **For `spec`, not blocking:** whether a value's depth is unbounded is
  not stated in words; appendix C §C.7 bounds written and expanded
  nesting only.

**2. The intrinsics depth rows suffice, with three additions.** The rows
of `design/intrinsics/ownership-and-disposal.md` §8 are the right seam:
both entries, both `Annotated` halves, the flat list, the shared subtree,
red first against today's walk, two plants and an armed source scan.
Missing, for `dev`(intrinsics) in the same change-set:

| Row | Why |
|---|---|
| A mixed alternation at depth 100,000: list inside `Annotated` inside list, through both halves in turn | each listed row nests one shape. The walk's hand-off between item kinds is exercised only when they alternate |
| Deep and wide: 100,000 levels, each with a few sibling elements; assert balance and that the worklist's peak length stays within a stated bound | the flat row bounds the worklist for width and the nested rows for depth, never both. An unbounded worklist moves the exhaustion from the stack to the heap |
| Coverage by the decode table: every tag whose fields hold a `Sexp` or an `SList` has a depth row, checked against the table and not against a written list | a variant added later, or a bracket form if the runtime value has one, would otherwise be released by a path no depth row sees |

- **The e2e consumer is enough as it stands:**
  `tests/s127_nesting_limit.rs::s127_nesting_macro_result_200000` releases
  a refused 200,000-deep macro result through the binary. It must stay
  green **after** `dev`(`src/`) deletes the temporary releaser in
  `marshal.rs`: that run, not today's, shows the intrinsics walk is the
  one in use. `dev`(`src/`) reports it with the deletion.
- **No new e2e cell.** Written nesting is refused at 512, so a deep
  `Sexp` reaches release only as a macro result, which that cell is.

### 19.36 Defect 1018: the fifth cell is masked, and what closes

From `dev`(platform)'s build and run 41 (9,646 run, 50 failed),
2026-12-09. Read from the log and the cell's source; nothing run. Review
of the platform change is in flight and this entry does not pre-empt it.

**The attribution is confirmed.**
`tests/exemplar_ownership_residue_s116.rs::sudoku_warm_serial_solve_retains_nothing`
and its control `warm_cache_hit_control_carries_no_ambient_residual` both
stop in setup: the cold compile is refused at the runner, `stdlib/test-runner.cl` (under `testing` at the time)
line 69, "`testing.runner/run-all` references `discover-tests`, which is
available only in the REPL". That is group 1 of §19.5, with the user.
Neither cell reaches its allocation count, so neither says anything
about 1018, for or against. The control was outside wave 3's list and
the subject on it; §19.27 already counts both under group 1.

**1018 closes on the four cells and the parity run. The fifth cell does
not hold it open, and is not credited to it either.**

- **Why it closes.** The defect is a mechanism: a block freed by the
  platform was not counted by the host. That mechanism is measured:
  `dev`'s module test red first at 0 frees for 1, two plants, the four
  `s124_print_balance_*` cells red until run 41 and green in it, and
  parity balanced in both modes where `str-concat` read 4 against 3.
- **Why the fifth cell is not needed for that.** It is the
  application-scale reading of the same class, a quantity and not a
  second mechanism. Its last reading, 2, was attributed to 1018 by
  measurement in S124 (O-1018). Nothing says it has another cause.
- **Why it is not credited.** "The warm solve now retains nothing" is
  unobserved. Marking the cell `fixed=S127` would report a measurement
  nobody took.

**What changes, for `test` with its next dispatch:**

| Item | Change |
|---|---|
| The subject's `// defect:` line | it no longer names 1018 as the cause of its red. It states: setup refused by the stdlib `testing` runner (group 1, with the user); the count is unread since 1018's fix |
| A one-off measurement, not a committed test | the cell's workload against a temporary copy of the standard library in which `run-all` does not reference `discover-tests`, placed ahead of the default by `CRANELISP_LIB`. Report the warm residual and the control's |

- **If the one-off reads 0 with the control at 0:** the application-scale
  reading is observed once, by hand. Recorded here; the cell stays red on
  group 1 until that is fixed.
- **If it reads anything else:** intake for `qa`, as the cell's own
  comment requires. 1018 stays closed; the remainder is a new defect
  with its own cell.
- **If the measurement cannot be arranged:** the claim stands as
  asserted, with the first unmasked run of the cell as its falsifier.
  Whoever fixes group 1 reports that cell's reading by name.

**Run 41's other reds, as reported:** three pins of the old ABI number,
which `test` is correcting; `facade_pif_rows`, which waits on the
baseline regeneration with the callback addition. `qa` reads the next
run for both.

**The band.** Spec §10's print rows and §12.3.1 are re-marked when the
platform review is clean and the pins are green, not before.

### 19.37 Defect 1018 adequate; the deep-release repro classified

Judged 2026-12-09 on the platform review, `test`'s wave 5 report (9,652
run; 59 failed, of which nine are sandbox-only) and run 41. Read only;
nothing run. `test`'s one-off measurement of §19.36 is still out.

**Defect 1018's change is adequate.**

| Evidence | State |
|---|---|
| The mechanism at the seam | `dev`'s module test red first (0 frees for 1), two plants caught |
| End to end | the four `s124_print_balance_*` cells red until run 41, green in it and after |
| Parity | balanced under `--run` and linked; `str-concat` read 4 against 3 before |
| Review | clean: the last release happens once, nothing touches the block after it, the counted free rebuilds the layout, the pre-initialisation fallback is unreached at startup, and a stale library is refused before dispatch |
| The ABI step, 11 to 12 | three pins corrected and green; a stale library's refusal is `platform_abi_version_mismatch_e2e` |
| `facade_pif_rows::platform_repr_c_field_order_frozen` | red until wave 6 regenerates the baselines. Expected, and `arch`'s to compare with the approved batch |

- **Residual:** the application-scale reading, as §19.36. Asserted until
  `test`'s one-off reports, or the cell is unmasked.
- **The band is re-marked with this entry:** spec §12.3's ownership row
  cites the four cells as green and says the exemplar cell's count is
  unread; the exemplar row names group 1 as the cause of its red.

**What `design`(platform) §4.6 should say.** Not "measured by the five
cells". The grade is **measured** for the mechanism, by: the module test
with its two plants; the four print-balance cells, seen red and green;
and the parity run in both modes. The fifth, application-scale cell is
named separately: it stops in setup on the standard library's test
runner, so its reading since the fix is **unobserved**, asserted with the
first unmasked reading as its falsifier. If `test`'s one-off reads 0,
§4.6 may add "observed once by hand, 0", with that wording.

**The deep-release repro: a confirmed symptom, grade B, carried. The
mechanism is not yet confirmed.**

- **Seen.** A 1,000,000-cell list dies with a segmentation fault and
  "stack exhausted" under `--run` and linked; 100,000 and 10,000 exit 42;
  the short list and the flat million-element `Vec` exit 42.
- **What that shows.** Depth, not size. It does not yet show *release*.
  The same evidence fits a builder that is not compiled as a loop: a
  call in tail position that is not a jump would exhaust the stack at the
  same depth, while building. The held-at-exit control was the one that
  separated the two, and `test` could not write it.
- **A control that can be written,** for `test`'s next dispatch:
  `long_loop_allocating_without_nesting`: the same builder, 1,000,000
  iterations, each allocating a cell and keeping only a one-cell list
  (`(Cons n Nil)` as the accumulator). Green means the builder is a loop
  and the fault is in walking the deep value, which is release. Red means
  the builder recurses: a different defect, against the tail-call rule,
  and it returns to `qa` at once because that one is not outside S127 by
  `arch`'s ruling.
- **Until that control is in,** the defect line's class stands and its
  locus stays provisional. `arch`'s reading of the drop functions is the
  expected outcome, not an observed one.
- **Grade B and carried** if the control is green: an ordinary data
  structure kills the process, with a report and no corruption. The two
  failing cells are the record; no action.
- **No bisection.** One order of magnitude places it: between 10^5 and
  10^6 in both modes. The exact size depends on frame and stack sizes
  that are not requirements, and a finer number would be read as one.

**Added 2026-12-09: the one-off measurement reads 0.** `test` ran the
exemplar cell's workload against a temporary standard library with the
discovery reference removed, supplied through `CRANELISP_LIB`, lenient
evaluation off. Warm solve: 39,781 allocations, 39,781 frees, residual 0.
Cold: 45,673 and 45,673. The control reads 0 warm and cold. The reading
before the fix was 2.

- **The application-scale residual of 1018 is discharged, observed once
  by hand.** It is not continuous evidence: the cell is still red in
  setup on group 1 and its defect line now says so. When group 1 is
  fixed the cell takes over, and a nonzero reading then is a new intake.
- **`design`(platform) §4.6 may add:** "the application-scale workload
  read 0 retained, once, by hand, on a library copy without test
  discovery; the committed cell is masked until the standard library's
  runner is fixed". Still not "five cells".
- **The measurement's limit:** the library copy differs from the shipped
  one by the removed reference, so it is the exemplar's solve and not the
  exemplar's test run that was measured. The cell measures the same
  solve.
- **1018's judgement is unchanged: adequate.** The residual row above is
  closed by this reading.

### 19.38 Adequacy of the depth-independent release

Judged 2026-12-09 on the role reports, review's findings, run 42 (9,664
run, 50 failed) and `crates/cranelisp-intrinsics/src/drop.rs`,
`drop/tests.rs` and `src/marshal.rs` read in source. `qa` ran nothing.
Nothing is committed.

**The intrinsics walk and the `src/` deletion are adequate. No re-review
is asked.**

| Evidence | State |
|---|---|
| One walk | `consume_sexp` and `consume_slist` each start `release_walk` and do nothing else; read in source |
| The depth rows, ten: the design's set and §19.35's three | eight seen red against the recursive walk at 100,000 levels on a 256 KiB stack, green after |
| The flat row | could not be red first: the old tail loop already handled it. It is a guard, and its exact peak of 1 is what detects |
| Plants | a child queued after a non-last decrement; the `sform` item omitted; a recursive call, caught by the scan; every child deferred. Each caught and removed |
| Review's required finding: the peak rows accepted a disabled observer | fixed with exact values, 1 for flat and 100,000 for deep and wide; removing the peak update turns both red. Read in source |
| The consumer | `src/`'s temporary `release_without_recursion` is gone from the tree; `src/marshal.rs` releases through `consume_sexp` only. `tests/s127_nesting_limit.rs::s127_nesting_macro_result_200000` is green in run 42, after the deletion: the intrinsics walk is the path in use |
| The suite | run 42's 50 are the carried set: 10 condition 55, 30 group 1, 3 held, 2 capacity, 2 deep release, 3 checkpoint (documents, two baselines) |

- **Why no re-review.** The fix after review changed tests only, and its
  detection is the plant review asked for, observed. Nothing in the
  release path moved after review read it.
- **Grades.** Release at any depth for a `Sexp`: **measured**, at the
  seam by rows that were red first, and end to end by a consumer that
  ran after its fallback was deleted. That recursion cannot return:
  measured for the spellings the scan names, in the region it reads; an
  alias or a helper outside it would pass the scan and be caught only by
  the depth rows. Review's advisory says the same and the comment now
  does.
- **The worklist is as deep as the value.** Deep and wide peaks at
  100,000 items for 100,000 levels: heap proportional to depth, where
  the stack was before. That is the design, and the bound is now exact
  in the row. Not a residual.

**Closed by this:** wave 3's residual "the marshal releaser" (§19.18).

**Still open beside it, not part of it:** release of a deep *user* value
through the backend's generated drop functions (§19.35, §19.37): two
cells red, carried, with one control owed by `test`. The two paths share
no code; this change does not touch that defect.

### 19.39 Three user rulings: reassessment and allocation

The user ruled on decisions 4, 1 and 3 on 2026-12-09 and `spec` recorded
them. Read from the spec text, run 42's log and the cells; `qa` ran
nothing.

**Decision 4 (A), S127-Q5: a default body's names resolve in the trait's
module.** Spec §7.1.5 "Name resolution"; §8.6.1 defers to it. The build
and the cells of §19.22 and §19.25 already hold it. Nothing is owed. The
band is marked with this entry: the paragraph cites six cells, Tested+Neg.
The "for `spec`" note of §19.22 is closed.

**Decision 1 (B), §9.6.1 against §9.12.1: a refused shrinking re-entry
keeps the macros already in effect.** Its other definitions do not
publish, the file is unchanged, and the diagnostic names both the
definitions it would drop and the macros kept.

- **The three held cells were written to the other answer.** They
  require the refusal to restore the checkpointed macro. Run 42 shows the
  build behaving as B: after the refused re-entry, `(a)` is 33, `b` is
  still 22, `f` still gives 11, and each cell fails only on "refusal
  preserves a: 11" or "a reflects entry-end decision".
- **One part of B is not built.** The diagnostic names the dropped
  definition and not the macro kept: "its expansion no longer defines
  `b` … (spec §9.6.1)", with no mention of `a`.
- **§19.15's case (b) and §19.16's regrade are settled by this:** `f`
  giving 11 beside `a` at 33 after a refused re-entry is the ruled state,
  not a defect.

| For `test`, now | Change | Expected |
|---|---|---|
| `begin_shrinking_output_with_expression_refused_as_shrinking` | the state clauses follow B: after the refusal `(a)` is 33 and `(b)` is 22. Add: the backing file is byte-identical across the refused turn | green |
| `reentered_call_with_nested_definition_shrinking_twin`, and the bare twin | the state clauses follow B: `(a)` is 33, `(f)` is 11, `f`'s record unchanged. Add the file clause | green |
| new `shrinking_reentry_diagnostic_names_the_macros_kept`, for `(begin (factory))` and the bare call | the first fixture: the refusal names `b` as dropped **and `a` as kept in effect**, in words that tell the two apart | red. `// defect: class=wrong-diagnostic locus=src/ found=S127 owner=/dev`; cite §9.6.1 |
| new `shrinking_reentry_without_a_checkpointed_macro_names_none_kept_control` | a factory whose new output defines no macro before it is refused | the refusal names the dropped definition and claims no macro kept | green expected; it stops a fix that always prints the clause |

- **Owner of the red:** `dev`(`src/`), the refusal's message. Grade D:
  the state is right and the report is incomplete. It is the sprint's own
  ruling, so it is built in wave 6, not carried.

**Decision 3 (b): an impl is replaced only in its declaring module, and
two different impls of one pair may not meet.** Spec §7.3 "Impl coherence
and declaring module", with §5.4.5, §7.11.2(a), §7.12.1 and REPL §15.6,
§18.7, §18.8.

- **§19.21's reading is superseded.** The cross-module turn conformed by
  the text of that day and is now a refusal. The observer recorded
  acceptance; it becomes the first subject below.
- **The cross-module restore row is withdrawn** (§19.21): under (b) the
  candidate is refused before any rollback of a differing prior exists.

For `test`, now; red until `dev` builds the refusal. No prelude; in
`tests/impl_redefinition_dispatch.rs`.

| Cell | Fixture | Requires |
|---|---|---|
| `impl_for_a_pair_held_by_another_module_refused_repl` | `t.cl` holds trait `Size`, type `A` and their impl (17). In `user`: import, call, then `(impl Size A (defn size [_] 42))`, call again | the turn is refused; the diagnostic says the pair is already implemented and **names `t` as the declaring module**; the second call still yields 17; no `user.cl` impl is saved; none of `ModuleError`, `impl$`, `cache` or a staging token |
| `two_modules_with_impls_of_one_pair_meet_refused`, `--run` and `--link` | `t.cl` as above; `main.cl` imports it and holds its own impl of the pair | exit 1; one refusal naming the pair and both modules, located at `main.cl`'s impl; `main` does not run |
| `two_library_modules_with_impls_of_one_pair_meet_refused`, `--run` | the trait and type in `t.cl` with no impl; `a.cl` and `b.cl` each implement the pair; `main.cl` imports both | refused, naming `a` and `b`. Neither is the trait's home, so the rule cannot rest on the home module |
| control `impl_replaced_in_its_declaring_module_repl` | the impl is entered in `user`, then re-entered in `user` | accepted; the call follows the replacement (§18.7) |
| control `impl_replaced_in_its_declaring_file_by_a_save` | `t.cl`'s own impl edited and saved in a session | accepted; the call follows the save |
| control `unrelated_modules_with_impls_of_one_pair_that_never_meet` | `a.cl` and `b.cl` each implement the pair; `main.cl` imports only `a` | accepted; dispatch is `a`'s (§8.6.7) |
| control `same_impl_reached_by_two_routes_is_one` | one impl in `t.cl`, reached through two importing modules that `main.cl` both imports | accepted: one declaration met twice is not two impls |
| negative `impl_for_a_pair_held_by_another_module_refused_after_restart` | the REPL subject, then `/quit` and a restart | the restarted session dispatches to `t`'s impl and reports no error: the refusal left nothing behind |

- **Defect line for the three subjects:** `class=silent-accept
  locus=src/ found=S127 owner=/dev`, locus provisional. The ownership
  facts exist (`ImplShell.impl_module`, `WrittenTraitImpl.impl_module`);
  `enrol_written_trait_impl` refuses a divergent shell with a
  cache-style message, which the first cell's exclusions reject.
- **Where the refusal belongs is not `qa`'s to say.** Typecheck holds the
  shell; the binary enrols. `arch` or the two `design` surfaces name the
  seam before `dev` builds; the cells do not depend on the answer.
- **The observer** `impl_of_one_pair_in_two_modules_observer` is retired
  by `test` when the first two subjects exist: they assert what it
  printed.
- **Grade B.** A session that replaces another module's impl and saves
  does not restart as it ran. The sprint's own ruling: built in wave 6.

**Sequence for wave 6.**

| When | Who | What |
|---|---|---|
| now | `test` | the three held cells to B (green); the diagnostic cell and its control; the eight coherence cells (three red, five green or guard); with §19.37's control `long_loop_allocating_without_nesting` |
| then | `arch` or `design` (typecheck, int) | the seam of the coherence refusal |
| then | `dev` | the kept-macros wording (`src/`); the coherence refusal |
| then | `qa` | acceptance of each red on its clause, then the wave 6 fresh run |

**Still with the user:** decision 2 (group 1) and ACT-1129. If ACT-1129
is ruled as an error at the declaration, S124-Q15's three
`s124_default_undefined_*` cells, the three `s124_trait_scalar_unimported_return_*`
cells and §7.1.5's band change with it; `qa` re-allocates then, and
nothing is touched before.

### 19.40 S127-Q6: an undefined name in a default body is an error at the declaration

The user ruled "1129: (ii)" on 2026-12-09; `spec` recorded it in §7.1.5
and appendix D as S127-Q6, superseding S124-Q15, and deleted ACT-1129.
Read from the spec diff and the cells; nothing run.

**The rule.** An undefined name in a default body is reported at the
`deftrait`, once its module or REPL turn completes. Later definitions in
the same file count; a later REPL turn's do not. The error identifies the
name where it is written, even if every impl overrides. §7.1's trailing
rule is unchanged, so `(size [self] Int)` without `Int` in scope is a
default body and now an error. Per-impl typing is unchanged. With
S127-Q5, "defined" means in the trait's own module.

**Six cells assert the superseded rule and flip.** All are owed by `test`
now; each is red until `dev`(typecheck) builds the check. A red for a
ruling that is not built carries no defect line.

| Cell today | Becomes | Requires |
|---|---|---|
| `s124_trait_scalar_unimported_return_is_default_declaration_accepted`, in `tests/spec_03_types.rs` | `s124_trait_scalar_unimported_return_refused_at_declaration_neg`, in `--run`, `--link` and REPL | refused; one error, "undefined name" naming `Int`, located at `Int` in the declaration; not `unknown type`. At the REPL the turn is refused and the next turn runs |
| `…_inheriting_impl_refused_neg` | name kept | still one error, at the declaration, and **only one**: the impl adds none |
| `…_overriding_impl_control` | `…_overriding_impl_still_refused_neg` | refused at the declaration: the override does not rescue it |
| `s124_default_undefined_declaration_accepted`, in `tests/spec_07_traits.rs` | `s124_default_undefined_refused_at_declaration_repl_neg` | the `deftrait` turn is refused naming `nosuch`; the following turn still yields 10 |
| `s124_default_undefined_inherited_reports_name` | name kept | exit 1; one error naming `nosuch`, located in the declaration |
| `s124_default_undefined_override_dispatches` | `s124_default_undefined_override_still_refused_neg` | exit 1, where it was exit 7 |

**New cells**, in `tests/spec_07_traits.rs`; no prelude.

| Cell | Fixture | Requires |
|---|---|---|
| `default_body_helper_defined_later_in_file`, `--run` and `--link` | the default calls `helper`, defined after the `deftrait` in the same file | accepted; an inheriting impl yields the helper's value |
| `default_body_helper_defined_later_in_one_repl_turn` | the same inside one `begin` | accepted |
| `default_body_helper_defined_in_a_later_turn_refused_repl_neg` | the `deftrait` in one turn, the helper in the next | the first turn is refused naming the helper |
| its control | the helper's turn first | accepted |
| `default_body_name_defined_only_in_the_implementing_module_refused_neg` | `th.cl`'s default calls `pick`; only `main.cl` defines `pick` | refused, located in `th.cl`. S127-Q5 and S127-Q6 together |
| `default_body_undefined_name_reported_once_with_many_impls_neg` | three impls, two inheriting | exactly one error |
| `default_body_defined_names_are_not_reported`, one cell with legs | the body uses `self`, a parameter, a `let` binding, a sibling method of the trait declared before it and one declared after it, an imported name and a module-qualified name | accepted. Each leg is a name the check must not report |
| `default_body_with_a_per_impl_constraint_is_accepted_at_declaration` | the body calls a method of another trait that not every type implements; the trait is declared with no impl, and with an overriding impl for a type without that other trait | accepted: the name is defined, and typing stays per impl |
| `default_body_two_undefined_names_both_reported_neg` | two undefined names in one body | both named, each at its place |

- **The negative legs matter most.** A check that reports every free
  name, or runs before the file's later definitions register, passes the
  refusals and fails `default_body_defined_names_are_not_reported` and
  the later-in-file cells.
- **`dev`(typecheck) owes** the check and a red-first module test; and a
  list of every existing cell that turns red with it. Fixtures across the
  suite may hold a default that names something undefined or defined in a
  later turn. Each is a fixture change for `test`, attributed by `qa`
  from the list, not rewritten by `dev`.
- **Unstated, for `spec`:** whether a refused `deftrait` leaves the
  trait undeclared. No cell asserts it either way.

**Checker findings repaired.** §19.22's link to the deleted action is
text now. Spec §7.3's coherence band cites the two subjects in the tree,
`impl_for_a_pair_held_by_another_module_refused_repl` and
`two_modules_with_impls_of_one_pair_meet_refused`, in place of the
retired observer.

**The band, now.** §7.1.5's heading says the three `s124_default_undefined_*`
cells assert the superseded rule and that the declaration check is
nonconforming and allocated. Spec §3.1 and §7.1's trailing paragraph
still cite `…_is_default_declaration_accepted` by its present name; `qa`
re-marks all three rows when `test` delivers the renames, since the
names change then.

**Sequence.** `test` now: the six flips and nine new cells, with §19.39
if not yet delivered. Then `dev`(typecheck): the check, its module test
and the list. Then `qa`: acceptance and the band.

### 19.41 Acceptance of §19.39's cells as `dev`'s targets

From `test`'s delivery, 2026-12-09: 9,673 run; 61 failed, of which nine
are sandbox-only, five are the new reds below and 47 are carried. Read
from the report and the cells; `qa` ran nothing.

**Accepted. Each red fails on its first clause, which is the fault.**

| Red | Fails on | Target for |
|---|---|---|
| `shrinking_reentry_diagnostic_names_the_macros_kept`, both calls | the refusal names the dropped `b` and not the kept `a` | `dev`(`src/`) |
| `impl_for_a_pair_held_by_another_module_refused_repl` | the turn is accepted, dispatch moves to 42 and the impl is saved | the coherence refusal |
| `two_modules_with_impls_of_one_pair_meet_refused`, `--run` and `--link` | exit 42, no refusal | the same |
| `two_library_modules_with_impls_of_one_pair_meet_refused` | exit 42, no refusal | the same |
| `impl_for_a_pair_held_by_another_module_refused_after_restart` | the restart gives 42 and `user.cl` holds the impl | the same |

- **The three held cells are green under ruling B,** with the
  file-unchanged clause. The hold of §19.17 is closed.
- **The four coherence controls and the no-macro control are green.**
  They are the silent leg: a refusal built too wide turns them red.

**The restart guard should flip with the refusal, and says something if
it does not.** It is red today only because the turn was accepted and
saved. Once the turn is refused, nothing is saved and the restart reads
`t`'s impl. If the subject turns green and the guard stays red, the
refusal is made after the save: a second fault, `dev`(`src/`).

**Clauses not yet exercised.** In the subjects, the declaring-module
name, the location and the absence of internal tokens are reached only
when a build refuses. So their detection is owed with the build:

- `dev` states, or plants, that a refusal naming the wrong module turns
  the REPL subject red, and that the cache-style message of
  `enrol_written_trait_impl` turns it red on the internal-token clause.
- `qa` reads each subject's passing output at acceptance, not its colour
  alone.

**One cell added, for `test` with §19.40.** The two-files subject has no
REPL leg at startup:
`session_starting_with_a_saved_impl_for_another_modules_pair_refused`: a
`user.cl` that already holds an impl for a pair `t` holds, and a session
started on it. Requires the refusal at load, naming both modules, with
`user.cl` unchanged, and the session locked or the entry refused as REPL
§14 and §15.6 state for a failing entry. Red expected. Without it a file
saved by an older build restarts into the refused state unreported.

**The deep-release mechanism is confirmed.**
`long_loop_allocating_without_nesting` is green in both modes: the
builder is a loop. With the flat `Vec` and short-list controls, the two
red cells fail on depth at release, as `arch` read. §19.37's hold is
lifted: grade B, carried, the cells are the record, no action. The locus
stays `crates/cranelisp-backend/src`; `dev`(backend) names the function
when it is scheduled.

### 19.42 Decision 2: the test runner leaves `testing`

The user ruled on 2026-12-09: "I think A works if you `/mod` out to a
isolated root module which is not referenced from entry. it would be
saved with the import so could be used from the repl without preventing
link and run." Read from the cells and logs; nothing run.

**What changes.** `dev`(`stdlib/`) moves the runner out from under
`testing` to a top-level module of its choosing; `testing` keeps
`assertions`. A program that imports `testing` no longer compiles a
module that references `discover-tests`. The runner is used from the
REPL in a root module the entry never imports.

**1. What flips, and what proves each.**

| Cells | Count | Proof |
|---|---|---|
| Those whose red is the refusal at the runner's `run-all`, other than the two below | 25 | each is green in the run after the move, **or** red on its own clause. `qa` reads every one that stays red: a red with a new message is that cell's own defect, hidden since wave 3 |
| `exemplar_ownership_residue_s116::sudoku_warm_serial_solve_retains_nothing` and its control | 2 | each reaches its count. The subject reads 0, as the one-off did by hand (§19.37); the control reads 0. A nonzero subject is intake for `qa`. `test` then gives the subject's defect line `fixed=S127` for 1018 |
| `exemplar_web`'s two server cells | 2 | **not known to be group 1.** They report "server exited before listening" with no diagnostic. Proof of membership: green after the move with nothing else changed. If red, `test` captures the server's stderr and `qa` attributes afresh |
| `regression::wave6_run_tests_batched_html_completes_without_crash` | 1 | the same: its output did not show the refusal. Green after the move is membership; red is a separate intake with its output |

- **The sum is 30,** §19.27's group. `qa` re-derives the list from the
  run after the move; the count is not a target.
- **The detection is already paid:** these cells have been red on this
  cause since wave 3, in every run.

**2. The user's pattern, as cells.** For `test`, after `dev`(`stdlib/`).
These use the standard library by necessity, so they sit with the stdlib
conformance exception in `tests/stdlib_conformance.rs`. `R` is the
runner's new module name.

| Cell | Fixture | Requires |
|---|---|---|
| `runner_from_an_isolated_root_module_leaves_the_entry_runnable` | a project whose entry defines `main` and a `test-` function, and a root file `scratch.cl` that exists, is empty and is imported by nothing. A REPL session: `/mod scratch`; import `R`; define a `test-` function in `scratch`; call `run-all`; then discover the entry's tests by naming its module, with `discover-here` or `primitives/discover-tests`; `/quit` | `run-all` reports `scratch`'s test and **not** the entry's (REPL §16.3: the current module, never through imports); the named call reports the entry's test by qualified name; `scratch.cl` is saved and holds the import (§15.4); the entry's file is unchanged. Then `--run` of the entry exits with `main`'s code, and `--link` builds and runs the same |
| `entry_importing_the_runner_module_refused_neg`, `--run` and `--link` | the entry imports the isolated module (and, as a second leg, `R` directly) | refused; the diagnostic names `discover-tests`, says it is REPL-only, and is located at the reference in `R`, with the chain from the entry (spec §8.3 chained diagnostic) |
| control `run_all_at_the_repl_runs_the_current_modules_tests` | in `user`: import `R`, define two `test-` functions, one failing; `run-all` | one result line per test, the failure reported; REPL §16 |
| `session_restart_with_the_isolated_runner_module_saved` | the first cell's project, restarted at the REPL | the session starts unlocked; `/mod` to the saved module and `run-all` works again |
| `mod_onto_a_root_module_with_no_file_is_refused_neg` | the first cell's project without `scratch.cl`; `/mod scratch` | refused as REPL §3.9 states for a module that does not exist; the active module is unchanged; no `scratch.cl` is created; the session is not locked. Then the file is created empty and `/mod scratch` succeeds, in the same session |
| `program_importing_testing_compiles_under_run_and_link` | an entry that imports `testing` and uses an assertion | exit as `main` says. The narrow regression for group 1: red today |
| `testing_no_longer_declares_the_runner_neg` | an entry that imports `testing.runner` by its old path | refused as an unknown module; no fallback |

- **Corrected 2026-12-09 on `spec`'s two confirmations.** `/mod` never
  creates a module (REPL §3.9): the root file exists first, and spec
  §8.1.1 makes it an independent module. `run-all` discovers the current
  module only (§16.3). The first cell and the added refusal cell above
  say so; `qa`'s first draft had both wrong. The existing
  `mod_onto_undeclared_child_is_unknown_module` covers an undeclared
  child, not a missing root file.
- **Isolation is a property of the entry's graph,** not of the file:
  it holds while nothing the entry reaches imports `scratch` (spec §0.2,
  §0.2.1). The negative cell is the other side of it.
- **A lead, not a requirement:** `dev`(`stdlib/`) may let `run-all` take
  module names, as Clojure's `run-tests` takes namespaces. If built, one
  cell is added: `run-all` with the entry's module named reports the
  entry's tests from `scratch`, and with none reports the current
  module's. Nothing is allocated until then.
- **Detection for the negative:** it is today's group 1 refusal, reached
  on purpose. Its red-first is every group 1 cell.

**3. References to the old path.** The suite names the runner or
`run-all` in nine test files; `tests/test_runner.rs`, `tests/link.rs`,
`tests/spec_12_runtime.rs`, `tests/stdlib_conformance.rs` and
`tests/spec_09_macros.rs` hold most. `dev`(`stdlib/`) reports every
reference in `stdlib/`, `exemplar/`, `examples/`, `user/` and `tests/`;
`test` rewrites those under `tests/`, and `docs` and `training` theirs.

- **`stdlib_conformance::stdlib_all_public_modules_compile_and_run` needs
  a decision, not a rename.** It compiles every public module under
  `--run`. A top-level runner is a public module that `--run` must
  refuse. `test` gives the cell a stated exclusion for `R` under `--run`
  and `--link`, and adds a REPL leg that loads `R`. An exclusion with no
  REPL leg would leave the runner compiled by nothing.
- **Fixtures that used the runner under `--run`** (the exemplar's test
  entry, `tests/test_runner.rs`) are not rewrites of a path: under the
  ruling that use is refused. `test` lists them; each moves to
  `cranelisp --test` or to the REPL pattern, and `qa` reads the list
  before they change.

**Sequence.** `test` finishes §19.40 and §19.41's startup cell first:
they do not touch the standard library and nothing here changes them.
Then `spec` confirms the two points above. Then `dev`(`stdlib/`) moves
the runner and reports the references. Then `test`: the rewrites and the
six cells. Then `qa`: the run after the move, read cell by cell against
this table.

### 19.43 S127-Q6 built: seven fixtures, one cell narrowed, two cells on a test fault

From `dev`(typecheck)'s delivery, 2026-12-09, and its run (9,689 run, 60
failed). Read from the log and the cells; `qa` ran nothing.

**The check is accepted as built, on what the run shows.** The refusal is
"undefined name `Int` in the default body of `T.f`", located on the name,
in the trait's file. Seven of §19.40's cells turned green, having been
red: measured end to end. The controls are green, including
`default_body_defined_names_are_not_reported` and the later-in-file
cells, which are the legs that reject a check built too wide.

**1. Seven cells newly red are fixture faults, and `test`'s.** Each ends a
trait method in an unimported `Int`. Until this build that was silently a
default body; S127-Q6 makes it an error, and each fails with the
undefined-name refusal on its own `deftrait` (read in the log for five of
the seven; the other two by `dev`'s report). Not a product defect: this
is the population §19.40 said `dev` would list.

| Cells | Change |
|---|---|
| `cache::cache_restores_sibling_written_trait_impls_for_dispatch`; `repl_introspection::bare_trait_lookup_includes_defn_section`, `deftrait_display_defn_section_lists_methods`, `display_type_lookup_shows_impl_section`; `spec_07_traits::trait_deftrait_impl_in_child_module_imported_dispatch_from_parent`; `spec_08_name_shadowing::deftrait_over_explicitly_imported_trait_rejected_neg`, `import_over_local_deftrait_rejected_neg` | write `primitives/Int` for the bare `Int` in the fixture; nothing else |

- **One thing to watch.** These fixtures meant a *required* method and
  were compiling a *default* one. With the type qualified the method is
  required for the first time. The three `repl_introspection` cells
  assert a display: if an assertion then has to change, and not only the
  fixture, `test` reports the before and after and `qa` reads it. The two
  shadowing negatives must still fail for their own reason, not this one.

**2. `default_body_two_undefined_names_both_reported_neg` asked for more
than the spec does. `qa`'s error; narrowed.** §7.1.5 requires that an
undefined name be reported and that the error identify it where it is
written. It does not require every undefined name in one run, and one
error for one refused form is how the compiler reports elsewhere. No
channel for several diagnostics is needed, and nothing goes to `arch`.

| For `test` | Change |
|---|---|
| rename to `default_body_two_undefined_names_reported_one_at_a_time_neg` | the body names two undefined things. Requires: one error, naming one of them at its own place; the same one in `--run`, `--link` and REPL. Then, with that name defined, the other is reported at its place. Then, with both defined, accepted |

- **Which name comes first is not asserted,** only that the modes agree
  and that neither is lost once the other is fixed.

**3. The two cells missing from the delta are red, as they were, and now
on a test fault.** `s124_trait_scalar_unimported_return_inheriting_impl_refused_neg`
and `…_overriding_impl_still_refused_neg` pass under `--run` and `--link`
and fail only at the REPL. Their fixture feeds the `deftrait` and the
`impl` as two lines, so two turns: the first is refused as required, and
the second reports "unknown trait: T". The cell counts two errors where
it asks for one.

| For `test` | Change |
|---|---|
| both cells, the REPL leg | the two forms enter as one `begin`, one turn; one error, at the declaration. Green expected |
| new `impl_after_a_refused_deftrait_turn_reports_the_trait_unknown_repl` | the two-turn sequence, kept on purpose: the first turn's refusal, then "unknown trait" for the impl, then a later turn that runs | green; it records what the build does |

- **What the two-turn output shows:** a refused `deftrait` leaves the
  trait undeclared. §19.40 flagged that as unstated. The build has an
  answer and the new cell pins it; `spec` adds the sentence or objects.

**The coherence refusal (IC-1).** Located at the `impl`, and the three
subjects stay red on the message, a debug rendering that `dev`(`src/`)
replaces next. Still `dev`'s targets as §19.41 accepted them; `qa` reads
their passing output then.

**For `test`, one dispatch:** the seven fixtures; the narrowed cell; the
two REPL legs and the new two-turn cell; `fixed=S127` on the §19.40 cells
that are green. Expected after it: the 60 less these ten, leaving the
coherence and kept-macros reds for `dev`(`src/`).

### 19.44 S127-Q6 review: the check is too wide on imported overloads and too narrow on patterns

Review of the S127-Q6 check returned two required findings, both
`dev`(typecheck)'s. Source read for each; nothing run.

- **Finding 1, wrong refusal.** `free_value_is_undefined` in
  `crates/cranelisp-typecheck/src/checker.rs` exempts an overload family
  only when `state.overloads` holds it, which is the family of the
  cluster being checked. An imported family reaches `lookup_declared`,
  has no single scheme, and is reported undefined. Review's report; no
  e2e cell shows it yet.
- **Finding 2, wrong acceptance.** `free_names` in
  `crates/cranelisp-typecheck/src/program/order.rs` binds a constructor
  pattern's bindings and never emits the constructor. A default whose
  pattern names an undefined constructor is accepted at the declaration.
- **§19.43's acceptance stands for what its cells measured** and is
  narrowed by these two: neither §19.40's negative legs nor its refusals
  had an imported family or a pattern in them.

All cells go in `tests/spec_07_traits.rs`, spec §7.1.5 (S127-Q6), every
mode unless a row says otherwise. `test` writes them before `dev`'s fix,
so each expected red is a measured detection.

**Finding 1: imported overloads.** `helpers.cl` defines `pick` as a
family of two clauses that return different values; the trait's default
calls it, one type inherits, and the cell asserts the value of the
clause chosen.

| Cell | The default's call | Expected now |
|---|---|---|
| `default_body_calls_an_imported_overloaded_function_qualified_accepted` | `helpers/pick` | red: refused as undefined |
| `default_body_calls_an_imported_overloaded_function_bare_accepted` | `pick`, imported by name | red |
| `default_body_calls_an_imported_overloaded_function_through_an_alias_accepted` | the module under an import alias, spelled as spec §8 gives it | red |
| `default_body_calls_an_overloaded_function_of_a_later_loaded_module_accepted` | qualified, into a sibling module the trait's module is checked before | red |
| `default_body_calls_a_same_module_overloaded_function_accepted` | a family in the trait's own module, one clause before the `deftrait` and one after | green; control |
| `default_body_calls_a_function_through_an_alias_accepted` | the alias form, `pick` not overloaded | not predicted; `test` reports it |
| `default_body_calls_a_function_of_a_later_loaded_module_accepted` | the later-loaded form, `pick` not overloaded | green; control for the retry |
| `default_body_names_a_missing_member_beside_an_imported_family_refused_neg` | `helpers/pikc`, where `helpers` holds the family `pick` | green; refused naming `helpers/pikc` at its place, one error |

- **The discriminator is the value.** Each accepting cell's two clauses
  return different numbers, so a fix that accepts the name and resolves
  the wrong clause fails.
- **The negative keeps the fix from going wide.** A fix that exempts
  every name of a module holding a family passes the four subjects and
  fails the last row.

**Finding 2: constructors in patterns.** The default is
`(value [self] (match self [(Missing x) x] …))`.

| Cell | Fixture | Expected now |
|---|---|---|
| `default_body_pattern_names_an_undefined_constructor_refused_neg` | no impl anywhere | red: accepted. Required: one error at the `deftrait`, naming `Missing`, located on the pattern's constructor |
| `default_body_pattern_undefined_constructor_refused_once_with_an_inheriting_impl_neg` | one inheriting impl | red on place: the error is raised at the impl. Required: the same single error at the declaration |
| `default_body_pattern_names_a_defined_constructor_accepted` | the type is defined before the trait; the arms bind a payload, use a nullary constructor and a wildcard | green; control. The value of each arm asserted |
| `default_body_pattern_constructor_defined_later_in_file_accepted` | the `deftype` follows the `deftrait`; one `begin` at the REPL | green now; guards the fix against checking before the file registers |
| `default_body_pattern_constructor_defined_in_a_later_turn_refused_repl_neg` | the `deftrait` in one turn, the `deftype` in the next | red: accepted |
| `default_body_pattern_names_a_qualified_undefined_constructor_refused_neg` | `(shapes/Missing x)`; `shapes` is loaded and has no `Missing` | red: accepted |
| `default_body_pattern_names_a_qualified_constructor_of_a_later_loaded_module_accepted` | `(shapes/Circle r)`; `shapes` is checked after the trait's module | not predicted; green required. This is the load gap review names |
| `default_body_pattern_binder_named_like_an_undefined_function_accepted` | the pattern binds `x`; no definition `x` exists | green; a binder is not a reference |

- **The qualified pair is worth having.** A qualified pattern is the
  only route by which a pattern can ask for a module not yet checked,
  and nothing else in the suite reaches it from a default body.
- **Not allocated: a bare undefined name alone in pattern position.**
  Whether that is a binder or a missing nullary constructor is the
  pattern grammar's rule, not S127-Q6's.

**Defect lines.** Finding 1's four subjects:
`// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs found=S127 owner=/dev`.
Finding 2's four reds: `class=wrong-accept`,
`locus=crates/cranelisp-typecheck/src/program/order.rs`.

**For `dev`(typecheck), after `test`.** One crate-private free-value
classifier used by `infer_var` and the check, as `design`(typecheck)
ruled; a red-first module test per finding. Done when the eight reds
and the two unpredicted cells are green and the six controls stay
green.

**Grade.** §7.1.5's S127-Q6 rule stays nonconforming on the band until
these are green; no band edit now.

### 19.45 Acceptance of §19.43, §19.44 and the startup cell; two intakes

Read from `test`'s report and its full log (9,710 run, 72 failed);
nothing run by `qa`. Against the checkpoint the failing set loses ten and
gains twenty.

**Accepted.**

- **§19.43.** The seven fixtures are green on the fixture change alone;
  the three introspection assertions are unchanged. The two scalar cells
  are green on one `begin`; the narrowed two-name cell and the two-turn
  cell are green. All ten removals are these.
- **§19.44.** The eight subjects are red, each on its own clause: four
  report an imported family as an undefined name, three accept a missing
  constructor, and one refuses at the impl. The six controls and both
  unpredicted cells are green. The instrument is measured for the eight
  refusals and acceptances the build reaches today; the place clause of
  the pattern cells is first exercised by the fix.
- **A second fault shown by the inheriting-impl cell.** Its error spans
  the whole pattern where the cell requires the constructor alone. The
  cell holds both clauses; `dev`(typecheck) meets both.
- **The startup cell** is red on one clause, internal tokens in the
  message, with the refusal, both module names, the saved impl's place,
  the unchanged file and the locked session all passing. It is
  `dev`(`src/`)'s target with the three coherence subjects.

**The same-module control: accepted as delivered, and the allocation was
wrong.** A family is one multi-signature definition, so "one clause
before the `deftrait` and one after" is two definitions of one name and
is refused. The two ordering legs, the whole family before the trait and
the whole family after, keep what the row was for: a name defined later
in the file is not reported.

- **One lead from it, unattributed.** `test` gave the method an explicit
  `Int` result to avoid "an unrelated unresolved result variable in REPL
  codegen". No log holds that output. `test` reports the unannotated
  program and what each mode prints; `qa` attributes it then. Until then
  it is a symptom reported second-hand and no cell.

**Intake 1: [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md)
recurred.** `repl_refused_turn_succeeds_after_parent_is_fixed` failed as
in run 12: after the repairing save, three turns answer that `p.c` has
no member `f`. Second failure in about forty-six full runs; none in
isolation.

- **Attribution unchanged: `dev`(`src/`), mechanism unknown.** The trace
  line "cache hit (.meta valid) for p.c" places the retry's table for
  `p.c` on the cache-restore path in `src/process_form/cache_restore.rs`.
  It does not show the cache as the cause: the cell prints its trace
  only when it fails, so nobody has read whether a passing run takes the
  same path.
- **What the line adds.** A valid cache entry for `p.c` exists by the
  retry, so the refused first turn compiled and cached the child. §19.15
  weakened the cache lead because a retry with the cache on yields 42;
  that measured the common order, not this one.
- **The discriminating control, owed by `dev`(`src/`):** the cell in a
  loop under load with the trace kept on passes too, then the same loop
  with the cache off. A pass without the cache-hit line beside failures
  that always carry it makes the restore path the mechanism. The same
  line on every pass leaves it a bystander.
- **Priority: raised within the sprint, grade unchanged.** Grade C still:
  wrong refusals for the rest of a session, no wrong value. The action's
  falsifier of "it is gone" has fired, so it can no longer close on
  non-recurrence; a bounded reduction belongs in wave 6. If the loop does
  not reproduce it, it carries on the action with this trace as its lead.

**Intake 2: the margin control is load sensitivity, and the control is
thin.** `s126_trace_reenter_work_margin_control` read A = 1.392 s against
B = 0.140 s and asks for ten times; it missed by 0.4 per cent, in a run
that took 423 s against the usual 265 s.

- **No product fault is shown.** The control measures two workloads, not
  the trace. Its subject, `s126_trace_reenter_other_thread_run`, passed
  in the same run, and a ninefold margin still leaves B entering and
  leaving while A waits.
- **First failure on its assertion.** The one earlier red, in wave 0's
  run 3, was a process that failed to start.
- **The weakness is the instrument's.** A does twenty times B's
  iterations and measured ten times its duration, so the threshold may
  sit at the nominal ratio with no headroom. `test` reports the ratio
  over ten isolated runs. If the nominal is under about fifteen, `test`
  lowers the control's factor to what the subject needs, with that
  reason in the cell; the workload stays, since the subject shares it.
- **No action filed.** The cell is the record, and a red here that is
  not near its threshold is a regression.

**The failing set, read.** Of the 72: twelve sandbox-only (nine of them
additions, `send` and `bind` refused by the environment); eight §19.44
subjects and the startup cell, allocated; these two intakes; the rest the
fifty-two unchanged, less the three `exemplar_web` cells counted in the
twelve.

**Sequence.** `dev`(typecheck): the classifier and §19.44's eight, both
clauses of the inheriting-impl cell. `dev`(`src/`): the coherence and
startup message, the kept-macros wording, and ACT-1127's loop. `qa`:
acceptance by reading the passing output, then the band for S127-Q6.

### 19.46 After `dev`(typecheck)'s classifier: one new defect, one cell asking too much

Read from run 42's log (9,712 run, 57 failed); nothing run by `qa`.
Against §19.45's run the failing set gains only `citation_drift`, which
`design` is repairing, and loses the nine sandbox additions, the three
pattern subjects, the two typecheck module tests, ACT-1127's cell and the
margin control.

- **The last two went green with no change.** For the margin control
  that is §19.45's reading. For ACT-1127 it is one more pass and no
  evidence; the loop is still owed.

**1. A default whose result comes from an overloaded call cannot be used
where nothing fixes the result's type.** The four imported-family cells
pass under `--run` and `--link`. At the REPL the declaration and the
impl are accepted, and the turn `(value 1)` is refused: "ambiguous type
in codegen view of `__expr`: residual Var(9) remains after parameter
defaulting".

- **S127-Q6's finding 1 is fixed.** The name is accepted in every mode.
  The cells now fail on a clause that is not theirs.
- **What the log already discriminates.** Imports are not needed:
  `dev` reports the same refusal with a same-module family. An
  annotation removes it: `default_body_calls_a_same_module_overloaded_function_accepted`
  differs by `:primitives/Int` on the body and is green at the REPL. An
  overload is needed: the unannotated controls with a single-clause
  `pick` are green at the REPL.
- **What it does not discriminate is the mode.** The batch legs evaluate
  the call inside `(primitives/pure …)` in `main`, which fixes the result
  to `Int`. The REPL turn fixes nothing. Whether this is a REPL
  divergence or a refusal in any position that leaves the result open is
  unread; the cells below read it.
- **A defect against spec §7.1.5.** A default method is a template
  instantiated per impl, and its type is inferred. For the `Int` impl the
  body's result is `Int`, so `(value 1)` has a type. Grade C: a valid
  program refused with a misleading message, no wrong value; an
  annotation on the body avoids it.
- **Attributed to `dev`(typecheck), mechanism unconfirmed.** The
  diagnostic is raised in `crates/cranelisp-typecheck/src/program/support.rs`,
  which is where it is detected. The suspected cause is that the trait
  method's own result stays a variable when the declaration cannot pick
  a clause, and a call does not take the result of the impl it resolves
  to. No control confirms that.
- **Not shown to be S127's.** The diagnostic and its site are unchanged
  at the sprint's starting commit, and the S127-Q6 check runs only at
  the declaration, which succeeds. No earlier cell held this program:
  every default calling a family carried an annotation and was read
  through `add-i64`. That is the record, not a measurement.

Cells for `test`, in `tests/spec_07_traits.rs`, spec §7.1.5. The fixture
is the family `pick` of §19.44, `(deftrait T (value [self] (pick self)))`
and `(impl T primitives/Int)`, all in one module.

| Cell | Position of the call | Expected |
|---|---|---|
| `default_result_from_an_overloaded_call_is_typed_by_the_impl_repl` | a REPL turn, `(value 1)` alone | red; required `:primitives/Int 41` |
| `default_result_from_an_overloaded_call_in_an_open_position_run` | `--run` and `--link`: `(let [v (value 1)] (primitives/pure 0))` in `main` | not predicted; required exit 0 |
| `default_result_from_an_overloaded_call_in_a_fixed_position_repl` | a REPL turn, `(primitives/add-i64 0 (value 1))` | not predicted; required 41 |
| `default_result_from_an_overloaded_call_differs_by_impl_repl` | a second `(impl T primitives/Bool)`; turns `(value 1)` and `(value true)` | not predicted; required 41 and 73 |
| `default_result_from_a_single_function_is_typed_by_the_impl_repl` | `pick` with one clause; `(value 1)` alone | green; control |

- **How the open cells read.** Red in the open `--run` position and
  green in the fixed REPL position: no mode divergence, one typing
  defect. Green in the open `--run` position: a divergence, and
  `dev`(`src/`) joins the attribution.
- **Defect line on the first cell, and on any other that is red:**
  `// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/support.rs found=S127 owner=/dev — provisional`.
- **The four imported-family cells** take `:primitives/Int` on the
  default body in their shared fixture, as the same-module control has.
  Green expected in every mode, and `fixed=S127` then; if any stays red,
  the suspicion above is wrong and `test` reports the output.
- **This answers §19.45's lead:** the "unresolved result variable" that
  made `test` annotate the same-module control is this refusal.

**Regression or not: one run decides, and it is `test`'s.** The sprint's
starting commit exported with `git archive` into the scratchpad and
built there with its own target directory, away from the shared tree;
then the first cell's three forms at its REPL. It costs one cold build.

- **Scope.** If the starting commit prints 41, S127 caused it and it is
  fixed in wave 6. If it refuses the same way, it is carried on the red
  cell, which is its record; no action is filed.

**2. The qualified-constructor cell asked for a wording the rule does
not fix.** `default_body_pattern_names_a_qualified_undefined_constructor_refused_neg`
is now refused once, at the constructor, in every mode: "module 'shapes'
has no member 'Missing'". The cell fails only because its helper demands
the words "undefined name".

- **The cell is reconciled; nothing goes to `dev`(`src/`).** S127-Q6
  requires an error at the declaration that names the missing thing at
  its place. This one does. §19.44 allocated "refused" and no wording.
- **For `test`:** the cell takes the clause its value twin
  `default_body_names_a_missing_member_beside_an_imported_family_refused_neg`
  already has: one error, naming `shapes` and `Missing`, at the
  constructor. Green expected, then `fixed=S127`.
- **One difference kept visible, not asserted.** A qualified miss does
  not say which default body it is in; a bare miss does. Both satisfy
  the rule.

**Sequence.** `test`: the five cells, the annotation, the wording clause
and the run at the starting commit, in one dispatch. Then `qa` reads the
three unpredicted rows and settles the attribution and the scope.

### 19.47 ACT-1127: reproduced, explained and fixed; the rebuild window is a row for this sprint

Read from `dev`(`src/`)'s report as relayed, run 43's log (9,714 run, 55
failed, none new) and the changed source; nothing run by `qa`.

**The mechanism is confirmed, by a control and not by the repro alone.**

| Measurement, the cell's stages looped at full load | Failures |
|---|---|
| before the fix, cache on | 8 in 28,000 |
| before the fix, cache off | 0 in 16,000 |
| after the fix, cache on (564 through a valid hit) | 0 in 24,000 |
| after the fix, cache off | 0 in 12,000 |

- **The artefact, in every failure:** a metadata file for `p.c` with no
  symbols, the current source hash and no object. The refused turn's
  discard swapped an empty table in before removing it, and an object
  pass landing between the two persisted it.
- **§19.45's question is answered.** Passing runs take the cache path
  too, so the hit was a bystander and the empty file the cause.
- **The after-fix figure is evidence.** At the earlier rate about seven
  failures were due in 24,000 runs; none came.
- **Two changes, read in source.** The discard removes the table in one
  step (`drop_table` in `src/session_v4/settle.rs`), and the metadata
  writer writes nothing for a module with no table
  (`src/session_v4/nice_worker.rs`).

**1. The action closes when review of the change is clean.** Its closing
condition, a reproduction and its fix, is met. `qa` deletes the filing
then; this section keeps the figures.

- **The e2e cell is not the guard and was never able to be.**
  `repl_refused_turn_succeeds_after_parent_is_fixed` caught this twice in
  about forty-six full runs. It stays as the observer of the symptom.
- **The guard is the module test,**
  `an_object_pass_for_an_unloaded_module_writes_nothing`, red first: it
  removes the table and runs the pass, and a writer that falls back to an
  empty table fails it every time.
- **The loop is not committed.** It is a one-off measurement of a rate,
  tens of thousands of runs long, and its result is recorded here. A
  suite cell that fails three times in ten thousand guards nothing.

**2. The rebuild window is the same fault by its other producer, and a
row for this sprint.** `displace_table` in `src/session_v4/lifecycle.rs`
still leaves a registered module with an empty table while it is
rebuilt, and the writer persists whatever table it finds.

- **Why it is not only a residual.** The harmless case is the one the
  report names: the rebuild's own pass overwrites the file. The harmful
  one is a rebuild that never gets a pass, because the saved source
  fails or the session ends first. The empty file then stands under the
  hash of the saved source, and the next session can restore that module
  as a valid hit holding nothing. That outcome is derived from source,
  not observed.
- **It can be made deterministic at the seam, so it needs no race.**
  `dev`(`src/`) writes the twin of the module test above: displace the
  table, run the object pass, require that no metadata is written. Red
  expected on this build, by reading the writer.
- **Then the fix, in the same change-set:** the pass persists only the
  generation it compiled, or nothing. `design`(int) states that rule in
  `design/int/int.md` §7.7 first; the writer should not be patched case
  by case a second time.
- **Grade.** With the test and the fix the property is measured at the
  writer. Without the fix it is a failing module test owned by
  `dev`(`src/`), which is its record; no action in either case.
- **Falsifier until then:** a metadata file with no symbols for a module
  whose source defines something, in any cache directory a run leaves.
- **No e2e cell.** The window cannot be forced from outside the process.

**Also read in run 43.** `shrinking_reentry_diagnostic_names_the_macros_kept`
is green, with its control; spec §9.6.1's band is `qa`'s to re-mark at
wave 6's acceptance. The coherence rendering moved to `dev`(typecheck).

### 19.48 The overloaded default at the REPL: my rule was too coarse, and the base comparison is respecified

Read from `test`'s report (9,722 run, 57 failed); nothing run by `qa`.
The failing set gains the two repros and nine sandbox-only cells and
loses the five §19.46 expected green.

**Accepted.** The five §19.46 cells as delivered; the four
imported-family cells green in every mode with the annotation, so
§19.46's suspicion survives its first test; the qualified-constructor
cell green on the reconciled clause. Each takes `fixed=S127`.

- **The margin control stands unchanged.** Ten isolated runs read 19.9
  to 20.5 against a required ten. §19.45's single miss was load halving
  the ratio once in about forty-seven runs; a repeat is a reason to look
  again, not this one.

**The rows, and what they do not show.**

| Cell | Result |
|---|---|
| bare call, a REPL turn | red, a residual variable in `__expr` |
| open position, `--run` and `--link` | green |
| fixed position, REPL | green |
| two impls, bare calls at the REPL | red on both turns |
| single-clause control | green |

- **§19.46 said a green open `--run` position makes this a mode
  divergence. That rule does not hold, and the error is `qa`'s.** The
  open `--run` cell put the call inside a `let` in `main`. The red REPL
  turn has the call as the whole expression, the root of the frame the
  REPL compiles. The two differ in mode and in position together, so
  they discriminate neither.
- **What is established:** the refusal needs an overloaded callee, no
  annotation, and the call at the root of a REPL expression. It does not
  need imports, and one impl or two makes no difference.
- **Attribution stays `dev`(typecheck), provisional.** The diagnostic is
  raised there and the typing is its concern. `dev`(`src/`) is not
  joined on this evidence.

Two cells separate mode from position, for `test`, beside the five:

| Cell | Program | Reads |
|---|---|---|
| `default_result_from_an_overloaded_call_at_a_function_root_run` | `--run` and `--link`: `(defn r [] (value 1))`, and `main` binds `(r)` in a `let` and returns `(primitives/pure 0)` | required exit 0; not predicted |
| `default_result_from_an_overloaded_call_inside_a_let_repl` | a REPL turn `(let [v (value 1)] 0)` | required `:primitives/Int 0`; not predicted |

- **Red at the function root under `--run` and green inside a `let` at
  the REPL:** one typing defect at a frame's root, the same in every
  mode. `dev`(typecheck) alone.
- **Green at the function root and red inside the `let`:** a divergence,
  and `dev`(`src/`) joins for how the REPL wraps a turn.
- **Any other pair:** reported to `qa` with the output; no attribution
  follows from it without another control.

**The base comparison, respecified.** The sprint's starting commit
refuses an impl with no method, which this sprint made legal (§19.23),
so the fixture never reached the call. The program below gives the impl
one required method and is otherwise the first cell's:

```clojure
(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))
(deftrait T (req [self] self) (value [self] (pick self)))
(impl T primitives/Int (defn req [x] x))
(value 1)
```

- **Run on both builds, four REPL turns each.** This build must refuse
  the last turn as the first cell does; if it does not, the added method
  changed the subject and the comparison is void.
- **The starting commit prints 41:** S127 caused it; fixed in wave 6.
- **The starting commit refuses the last turn with the same residual:**
  it predates S127 and is carried on the two red cells, no action.
- **The starting commit refuses an earlier turn:** the program was never
  accepted there, so nothing regressed; carried likewise. `test` reports
  which turn and the message.

**Scope until that run:** not scheduled into wave 6. The two red cells
are the record either way.

**ACT-1127 stays open.** §19.47 let it close on a clean review. Review
confirmed the unload path closed and found the object-pass rule
incomplete: a claim taken after the generation bump and before
re-registration snapshots the placeholder, the tests cannot tell one
bump order from another, and live publication is not bumped. That is
§19.47's rebuild window, found by review to be wider than `qa` read it.
`design`(int) amends §7.7 and `dev`(`src/`) rebuilds red first.

- **For adequacy.** The first version of the rule was built before its
  tests, with plants as its only evidence. A plant shows a test can
  fire; it does not show the test was written against the fault. That
  version is asserted, not measured, and the rebuild's red-first tests
  are what `qa` reads. They must fail on the bump order review named.

### 19.49 The overloaded default is an S127 regression; the ordering gap needs evidence; the startup recovery cell

Read from `test`'s report (9,728 run, 59 failed, the two position cells
and nine sandbox-only cells added, none removed) and review's re-check of
the `src/` change; nothing run by `qa`.

**1. A regression caused in S127, `dev`(typecheck)'s, fixed in wave 6.**
The comparison is valid: this build refuses the fourth turn of §19.48's
program and the sprint's starting commit prints `:primitives/Int 41`.

- **Both position cells are red, so there is no divergence and no
  position rule.** At a function root under `--run` and `--link`:
  "ambiguous type; add an annotation to pin the type of the polymorphic
  value bound in `main`". Inside a `let` at the REPL: the residual
  variable. With §19.48's green rows the reading is one fault: the
  result of a default whose body calls a family is left a variable, and
  every use that does not fix it from outside is refused.
- **§19.48's open `--run` cell was green for a reason `qa` has not
  read.** It bound `(value 1)` directly in `main`'s `let`; the function
  root cell binds `(r)`. Not pursued; the fix is judged on all seven
  cells.
- **`dev`(`src/`) is not joined.** Two diagnostics from two sites report
  the same missing type.
- **Seven cells are the target:** the two red of §19.46, the two of
  §19.48, with the three green as controls. Their defect lines lose
  "provisional" on the owner and keep it on the locus.

**The lead inside the sprint's change.** The sprint is one uncommitted
tree on the starting commit, so no commit can be bisected; the lead is
by mechanism.

- **Excluded: the shared classifier and its family step.** `test` met
  this refusal while writing §19.44's same-module control, before
  `dev` built the classifier (§19.45's lead, the reason for that cell's
  annotation).
- **Unlikely: the S127-Q6 check.** It runs at the declaration and reads;
  the declaration and the impl succeed.
- **First candidate: when a generated default's type is settled against
  when its family call is selected.** The single-clause control is green
  and an annotation cures it, so what fails is a result that waits on
  clause selection. Wave 4 changed both sides: the family in an
  inherited body is now keyed and owned by the trait's home (S127-Q5,
  `scoped_overload_key` and the overload homes in
  `crates/cranelisp-typecheck/src/infer.rs`, `generate_default_methods`
  in `traits/impl_check.rs`), and impl nodes are now ordered and
  generalised with the functions (condition 54, `program/order.rs`).
- **Second: the call's result no longer taken from the resolved impl.**
  The return-type dispatch path in `traits/dispatch.rs` was rewritten in
  this sprint.

Two controls for `test` split the candidates, in `tests/spec_07_traits.rs`,
spec §7.1.5 and §5.1.2, each a bare REPL turn required to print 41:

| Cell | Program | Reads |
|---|---|---|
| `impl_method_result_from_an_overloaded_call_is_typed_repl` | the impl writes the method itself, `(defn value [x] (pick x))`, over a required `value`; turn `(value 1)` | red: not about defaults; the order of impl methods and clause selection. Green: the generated default alone |
| `function_result_from_an_overloaded_call_is_typed_repl` | no trait: `(defn v [x] (pick x))`; turn `(v 1)` | red: not about traits at all. Green expected |

- **Both run on the starting commit's build as well,** which `test`
  keeps. A cell red there is no part of this regression and is reported
  apart.

**2. The ordering gap needs evidence this sprint; inspection does not
dispose of it.** Review: the tests show a claim is excluded while a
generation is open, and stay green if the opener moves below the
mutation but above the hook.

- **"One opener at the head of each site" is a reading of today's
  source, not a structural argument.** A late opener compiles. It is the
  exact ordering whose absence produced ACT-1127 at eight in 28,000, a
  rate no suite run sees, so nothing but this evidence would catch its
  return.
- **Preferred, structural:** the mutation takes proof of the open. The
  opener returns a token that `displace_table` and the publication write
  require, so the late order does not compile. It is internal to the
  binary and needs `design`(int)'s §7.7 to say so.
- **Accepted, measured:** a hook between the opener and the mutation at
  each site, with a test that a claim is refused there, shown red with
  the opener moved below the mutation.
- **Same change-set as item 3.** ACT-1127 closes when both are in and
  review is clean.

**3. Startup recovery closing an empty entry under the failing file's
hash.** `dev`(`src/`) fixes it red first at the module seam; that test is
the guard. One e2e cell for the outcome a user would meet, for `test`,
in `tests/impl_redefinition_dispatch.rs` beside the other restart cells
or where `test` keeps restart fixtures, spec §8.5.4:

| Cell | Stages | Requires |
|---|---|---|
| `session_restarted_on_an_entry_that_failed_typechecking_reports_it_again` | an entry that parses and fails typechecking, cache on; a first session with two idle turns, then quit; a second session; then the file repaired and a third | the second session reports the same failure at the same place as the first, and no definition of the entry resolves; the third evaluates the entry's function |

- **Not predicted on either build.** The first session's pass may or may
  not land before it quits, so green before the fix proves nothing;
  `test` reports whether the cache directory held an entry with no
  symbols after the first session. That file is §19.47's falsifier.
- **A control:** the same three sessions with the cache off, green.

**Sequence.** `test`: the two controls on both builds and the restart
cell. `dev`(typecheck): the regression, red first at its seam, with the
seven cells. `dev`(`src/`): items 2 and 3. Then `qa` reads the runs,
deletes ACT-1127 and re-marks the band.

### 19.50 The regression is narrowed to generated defaults and ready for `dev`; one control retired

Read from `test`'s report and its two-build comparison (9,733 run, 60
failed; one non-sandbox addition, nine sandbox-only); nothing run by
`qa`.

**1. The plain-function control is retired, and it was malformed by
`qa`.** `(defn v [x] (pick x))` has nothing to choose a clause by, so
both builds refuse the definition as an ambiguous call. That is the
language's rule, not a finding. `test` deletes
`function_result_from_an_overloaded_call_is_typed_repl`.

- **No replacement.** It was to tell "not about traits" from "about
  traits". The explicit-impl control already answers the narrower
  question, and a red cell asserting something the language refuses
  misleads whoever reads the suite next.

**2. The restart cell is accepted as an observer, not as the guard.**
`session_restarted_on_an_entry_that_failed_typechecking_reports_it_again`
and its cache-off control are green: the second session reports the same
failure at the same place, and the third works after the repair.

- **Asserted, not measured.** It was written after the fix, and the first
  session left no metadata for the entry, so on this fixture the pass at
  fault may never have run. A green here before the fix would have been
  as likely.
- **The guard is `dev`(`src/`)'s module test,** red first. `qa` reads it
  with the ordering evidence of §19.49 before ACT-1127 closes.

**3. The regression is ready for `dev`(typecheck).**

| Control | This build | Starting commit |
|---|---|---|
| the default generated for the impl | refused where nothing fixes the result | 41 |
| `impl_method_result_from_an_overloaded_call_is_typed_repl`, the impl writes the method | 41 | 41 |

- **The fault is in the generated default alone.** An impl method with
  the same body is typed on both builds.
- **That moves the lead.** Impl-node ordering (condition 54) applies to
  a written method too, and the written method is fine, so it drops to
  second. First is the path only a generated default takes: its body is
  checked under the trait's home, and its family call is keyed and
  selected there (S127-Q5: `generate_default_methods` in
  `crates/cranelisp-typecheck/src/traits/impl_check.rs`,
  `scoped_overload_key` in `infer.rs`). The suspicion is that the
  selection made under the home key does not reach the generated
  method's recorded result. Unconfirmed; `dev` confirms or replaces it
  with a red-first module test at the seam it finds.
- **Done when:** the four red cells of §19.46 and §19.48 are green; the
  three green cells and the explicit-impl control stay green; and
  §19.25's and §19.26's home-capture cells stay green, since a fix that
  drops the home key would cure this and reopen S127-Q5.
- **The band stays as it is** until that run.

**The user's rulings of 2026-12-09, for wave 6's re-mark.** A REPL
session is one program for §7.3's meeting rule, as built and as `spec`
has recorded in §7.3 and §8.6.7. The `deftrait` echo stays names only.
`qa` re-marks both at acceptance, with the coherence subjects and the
startup cell that went green in run 44.

**Sequence.** `test`: the deletion. `dev`(typecheck): the regression.
`dev`(`src/`): §19.49's items 2 and 3. Then wave 6's acceptance run to
`qa`.

### 19.51 The regression is fixed; a drain-order defect carried; a save that updated to nothing

Read from run 51's log (9,735 run, 49 failed) and the coordinator's
relay of `dev`(typecheck)'s report; nothing run by `qa`.

**1. Three cells accepted, subject to review.**
`default_result_from_an_overloaded_call_is_typed_by_the_impl_repl`,
`…_differs_by_impl_repl` and `…_inside_a_let_repl` pass, with the three
controls, the explicit-impl control and the home-capture cells of §19.25
and §19.26. Each takes `fixed=S127`.

- **§19.50's lead was wrong and its guard was right.** The cause was the
  defect-1074 deferral covering only concrete schemes, so a default
  whose result waits on a family call was generalised before the
  selection. The home key was not involved and is untouched.
- **One negative leg the fix needs and no cell holds.** A method is now
  held monomorphic while its result has a variable its parameters do not
  bind. Spec §3.11.3 admits a definition whose result alone is
  polymorphic. A default of that kind must still be usable at two types:

| Cell, for `test` | Program | Requires |
|---|---|---|
| `default_with_a_result_only_variable_is_used_at_two_types` | no prelude; an `Option`-shaped type defined inline; `(deftrait T (nothing [self] None))`, one inheriting impl; one function uses `(nothing 1)` as an option of `Int` and another as an option of `String` | accepted in every mode, both uses evaluated. Not predicted |

  Red means the deferral trades this regression for another, and it
  returns to `dev`(typecheck) before review closes.

- **Review's blocking finding, added 2026-12-09, as a second cell.** The
  deferral holds a method monomorphic whenever its result has a variable
  outside its parameters and any work is pending, whether or not that
  work decides the variable. The method becomes a template only at
  finalize, after the last harvest of instances, so a caller in the same
  cluster gets none. Derived from source by review; not executed.

| Cell, for `test` | Program | Requires |
|---|---|---|
| `generic_impl_default_with_pending_family_call_and_result_only_variable_is_instantiated` | no prelude; a parameterised option-shaped type `(Opt a)` defined inline; the family `pick`; a default that binds `(pick 1)` in an unused `let` and returns `[]`; `(impl T (Opt a))` inheriting it; in the same module, one function takes the default's result on an `(Opt Int)` as a `Vec` of `Int`, another on an `(Opt String)` as a `Vec` of `String`, each reduced to a number by a primitive `test` chooses | accepted and evaluated in every mode. Red expected, by review's reading |
| its control | the same with the `let` removed, so nothing is pending | green expected |

- **It belongs end to end as well as at the module seam.** A caller
  left without an instance is a refused or unlinkable program, visible
  in every mode, and the first cell alone would pass a fix that handles
  a concrete receiver only. `dev`(typecheck) owes the red-first module
  test review asks for; both cells are its target with the three
  accepted above.
- **The acceptance in item 1 is narrowed by this:** the three cells show
  the regression gone; they do not show the deferral safe.

**2. The function-root cell: a defect, older than S127, carried on a red
cell rewritten to its real subject.** `(defn r [] (pick 1))` has a
result: the clause for `Int` returns an `Int`. Used as `(let [v (r)] …)`
it is refused as ambiguous, on this build and on the starting commit.

- **It is not §3.11's rule.** §3.11.3 admits a result that is
  legitimately polymorphic. This result is not polymorphic; it is
  generalised before its family call is selected.
- **Not a regression and not about defaults,** by `dev`'s report: the
  plain form fails on both builds, and the cell's own program failed
  earlier on the starting commit with a different message. Grade C: a
  valid program refused, no wrong value, an annotation avoids it.
- **The cell is rewritten, not kept as it stands.** A red that names
  defaults for a fault that has none would send the next reader to the
  wrong place. `test` replaces
  `default_result_from_an_overloaded_call_at_a_function_root_run` with:

| Cell, spec §5.1.2 and §3.5.2, `--run` and `--link` | Program | Expected |
|---|---|---|
| `function_result_from_an_overloaded_call_is_typed_before_its_use` | `(defn r [] (pick 1))`; `main` binds `(r)` in a `let` and returns `(primitives/pure 0)` | red; required exit 0 |
| its control, annotated | `(defn r [] :primitives/Int (pick 1))` | green |
| its control, fixed position | `main` returns `(primitives/pure (r))` | not predicted; required exit 41 |

- **Defect line:** `// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program found=S127 owner=/dev`.
- **Corrected 2026-12-09: the replacement waits on one run.** Review is
  right that the comparison above is not like for like. The plain form
  failing on the starting commit says nothing about the inherited
  default at a function root there, and the default cell's own fixture
  never reached the question on that build: its impl has no method,
  which the starting commit refuses. `test` runs, on both builds under
  `--run`, §19.48's comparison program with `(value 1)` replaced by
  `(defn r [] (value 1))` and a `main` that binds `(r)` in a `let` and
  returns `(primitives/pure 0)`.
- **The starting commit exits 0:** the default at a function root is an
  S127 regression. The default cell stays, on that fixture, red, for
  `dev`(typecheck) in wave 6; the plain cell is added beside it and is
  the only one carried.
- **The starting commit refuses it as this build does:** as written
  above. The default cell is replaced by the plain one and carried.
- **This build must refuse it,** or the added method changed the subject
  and the run decides nothing.
- **No action.** The red cell is the record. Moving the drain is
  `design`(typecheck)'s decision under its §5.4, taken when the cell is
  scheduled; it is listed among S127's carries.
- **§19.50's retired control is still in the tree** and red in run 51.
  `test` deletes it in this dispatch.

**3. The save cell is intake, not noise.**
`refused_dotted_entry_save_stays_refused` failed once and passed on
three reruns. The failing output: the recovery save is announced as
"[updated: str.cl]", the lock clears, and the next turn `(s)` answers
"undefined variable: s".

- **A module reported updated without its definition** is a wrong
  outcome whatever its rate. Its only earlier red, in wave 3's run 11,
  was the defect the cell was written for.
- **Attributed to `dev`(`src/`), mechanism unknown.** It is the symptom
  of [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md),
  a table without its definitions, by a different route: a rebuild after
  a refusal, not a retry after one. The entry here was refused and then
  rebuilt, the path §19.49's item 3 found closing an empty entry.
  Whether that is the cause is unread.
- **Recorded on that action,** which stays open. Owed by `dev`(`src/`):
  the cell looped under load with the module trace on, on the tree
  before and after items 2 and 3 of §19.49. Zero after, against some
  before, joins it to that fix. Failures after make it a second fault
  with its own reduction.
- **Grade C,** as that action: a wrong refusal in a session, no wrong
  value.

**Sequence.** `test`: the result-only cell, review's cell and its
control, the function-root run on both builds and then the cell it
decides, the deletion. `dev`(typecheck): review's finding, against those
reds. Review again after it. `dev`(`src/`): §19.49's items and this loop.

### 19.52 The save cell is a second fault: a stale typecheck pass credited to a new registration

Read from the coordinator's relay of `dev`(`src/`)'s loop report; its
scripts and binaries are in the scratchpad's `cell51` directory. Nothing
run by `qa`.

| Loop of `refused_dotted_entry_save_stays_refused`, 2,000 runs under load | Failures |
|---|---|
| before §19.49's fixes | 18 |
| after them | 18 |
| cache off | 23 |
| the recovery save made atomic | 17 |
| serial, 300 runs | 0 |

- **Not ACT-1127.** That fault needed the cache and went to zero with
  its fix. This one keeps its rate with the cache off and with the fix
  in or out. §19.51 recorded it on that action as a possible second
  route; it is a separate fault and comes off that record.
- **Reduced to four steps:** the refused entry's own save; `text.cl`
  created with `(mod str)`; the recovery save; `(s)`. 28 in 2,000.
  Without the first step, none in 2,000.

**1. Attributed to `dev`(`src/`), grade C, in scope for wave 6.**

- **Grade C:** a saved module reported updated whose definitions do not
  resolve until the next save. A wrong refusal, no wrong value.
- **In scope because it is S127's own work, unfinished.** The sequence,
  a refused dotted entry recovered by creating its parent, became
  reachable in this sprint, and the cell carries `fixed=S127`. At one
  run in a hundred under load that mark is not yet true.
- **And because it costs the suite its meaning.** A cell that goes red
  about once in a hundred full runs for a known reason teaches readers
  to rerun reds.
- **If `design`(int) finds the repair is not bounded,** `qa` files an
  action then and the mark on the cell changes; not before.

**2. The mechanism is a reading of the trace, not yet confirmed.** As
reported: the recovery save rebuilds the entry and loads `text`; a worker
registers `text.str` from `(mod str)` and starts typechecking it; the
rebuild re-registers `text.str` while that pass runs; the stale pass is
credited as the module's typecheck and the new registration never gets
one.

Three things confirm it, all `dev`(`src/`)'s:

- **A deterministic module test at the scheduler,** red first: register
  a module, start its pass, register it again, let the first pass
  finish. Required: the module is not typechecked for the second
  registration, and the second gets a pass of its own. This is the
  control, and afterwards the guard.
- **The trace kept on passing runs too, and tabulated.** A stale
  completion after the re-registration in every failure and in no pass
  confirms it. The same interleaving in runs that pass refutes it as
  sufficient.
- **The first step explained.** The fault needs the entry's own refused
  save. A mechanism that does not say why is incomplete; the likely
  reason, that the save leaves an entry which turns the later
  registration into a re-registration, is a guess.

After the fix the loop reads zero in 2,000 where about eighteen were due.

**3. `test` does not commit the reduction as a cell.** At 28 in 2,000 it
would pass nearly every run and guard nothing, and the suite already
holds one observer of this fault.

- **`test` adds a comment to the existing cell** naming the four steps,
  the rate, and that the first step's role is unexplained. That is the
  partial reduction's record until the module test lands.
- **The durable repro is the module test above.**

**ACT-1127 closes on the ordering round when review is clean. Agreed.**
This fault is of a different class and does not hold it open.

- **One condition from §19.49 stands for the write `arch` is ruling
  on.** If the shell staging write in the types crate cannot take the
  opener's token, that site takes the measured form: a hook between
  the open and the write, with a test shown red for the late order.
  A site with neither leaves the ordering asserted there, and the action
  open.
- **`spec` has added the refused-`deftrait` sentence to §7.1.5;** that
  handoff is closed, and `impl_after_a_refused_deftrait_turn_reports_the_trait_unknown_repl`
  is cited on it at wave 6's re-mark.

### 19.53 §19.51 delivered: `qa`'s two-type demand masked review's cell; the result-only refusal is unattributed

Read from `test`'s report and its set difference (9,739 run, 61 failed);
nothing run by `qa`.

**Accepted as delivered.** Six cells, the default function-root cell
replaced and §19.50's retired control deleted.

| Cell | Predicted | Observed |
|---|---|---|
| `default_with_a_result_only_variable_is_used_at_two_types` | none | red: "expected String, got Int" in the `Int` consumer |
| `generic_impl_default_with_pending_family_call_and_result_only_variable_is_instantiated` | red, no instance | red, the same mismatch |
| `generic_impl_default_with_result_only_variable_and_nothing_pending_is_instantiated` | green | red, the same mismatch |
| `function_result_from_an_overloaded_call_is_typed_before_its_use` | red | red |
| `…_is_typed_with_a_result_annotation` | green | green |
| `…_is_typed_in_a_fixed_position` | none | red: `main` is left an `IO` of a variable |

**1. The red control is `qa`'s fixture, and it hid review's mechanism.**
Review's scenario has one consumer, at `(Opt Int)`. §19.51 gave the cell
two, at two types, to hold §3.11.3 as well. All three red cells fail on
that second type, before any instance is asked for.

- **What the three reds show:** a default whose result has a variable of
  its own is one type for the whole module. The mismatch names the
  second consumer's type inside the first, so the method is not
  generalised before its users.
- **What they do not show:** whether pending work matters, which was
  review's point, and whether this is the deferral, something older, or
  not the language's rule at all.
- **Not shown to be a defect yet.** §3.11.3 admits a named definition
  whose result alone is polymorphic, and §7.1.5 says a default is typed
  as any expression is. Whether a generated method is such a definition
  is `qa`'s reading, not a sentence in the spec. The defect lines on
  these three cells are provisional.

**Review's pair, re-fixtured, for `test`.** One consumer each, as review
wrote it:

| Cell | Change | Expected |
|---|---|---|
| `generic_impl_default_with_pending_family_call_is_instantiated_for_its_caller` | the pending-`let` body; only the `(Opt Int)` consumer, result a `Vec` of `Int`; witness 1 | red, a caller without an instance |
| `generic_impl_default_with_nothing_pending_is_instantiated_for_its_caller` | the same with `[]` alone | green |

These replace the two `generic_impl_…` cells above. A red control again
returns to `qa` before anything goes to `dev`.

**Controls for the two-type refusal, for `test`.** Each is the first
cell's program with one change; the impl gains a required method
`(req [self] self)` so the starting commit can read it.

| Control | Change | Builds | Reads |
|---|---|---|---|
| A | none but the required method | both, as REPL turns and as a file | the starting commit accepts: caused in S127 |
| B | the impl writes `(defn nothing [x] None)` itself | both | red on both: no default is involved, and the question is the language's |
| C | the `String` consumer removed | this build | green, or the fixture has a second fault |
| D | the two consumers entered in REPL turns after the impl's turn | this build | green: the method is general once its turn is over, and only use inside its own cluster is refused |

- **A accepted on the starting commit and refused here:** an S127
  regression for `dev`(typecheck), with C and D to say whether the
  deferral or the ordering of impl nodes did it.
- **A and B refused on both builds:** not a regression. `qa` puts the
  question to `spec`, whether a trait method may be general in a result
  variable of its own, and the cell is re-marked on the answer.
- **The starting commit refuses a file form earlier,** as it did the
  function-root subject, with "no overloaded function" or the like:
  only the REPL form reads there, and `test` says so.

**2. What `dev`(typecheck) gets now: review's finding and nothing else.**
Its targets are the red-first module test review asked for and the
re-fixtured pair once `test` delivers it. The two-type cells are not its
targets until A reads.

**The plain-function defect has a second face.** With `main` returning
`(primitives/pure (r))` the program is refused as well: `r` is general
in its result, so `main`'s result is undetermined. The fault is not
limited to an open position. Both cells stay red on §19.51's defect line
and are carried together.

- **The function-root comparison followed §19.51's second branch,**
  correctly. The starting commit refuses the subject at the impl, "no
  overloaded function: pick": the wave 4 defect for a default calling a
  family from a file. It accepted the same forms as REPL turns
  (§19.48), which is why only the REPL comparison could show the
  regression of §19.49.

**3. The three `exemplar_web` reds are not new, and §19.45 misfiled
them.** They are in run 52's set, and `test` reported them red outside the
sandbox at run 49 as well. In the
sandbox they fail on a refused socket; outside it they fail on the
library's test runner, which is §19.27's group 1 and waits on
`dev`(`stdlib/`) under §19.42. §19.45 counted them among the
sandbox-only twelve; nine are sandbox-only and these three are
group 1.

**The set, read.** Fifteen added: the five reds above, nine sandbox-only
cells that pass outside it, and
`fq_stacked_bound_trait_through_alias_resolves_in_aliased_module`, which
failed writing its fixture to a full disk and passed alone. Two removed,
both deletions. An environment failure; nothing to attribute.

**From review, for the record.** Both §19.49 findings are closed on the
token round. Two new ones are with `design`(int): overlapping opens of
the home table, and preamble and docstring mutations made with no
token. ACT-1127 stays open until those are disposed, since §19.52's
condition is the same one: a site with neither a token nor a measured
order.

### 19.54 Review's pair accepted; the two-type refusal is older and decided by §3.5.2; row IS-1 read

Read from `test`'s report and set difference (9,740 run, 59 failed), the
run after row IS-1 (9,740 run, 51 failed, outside the sandbox) and
review's IS-1 output; nothing run by `qa`.

**1. The pair is accepted and its red is ready for `dev`(typecheck).**

| Cell | Predicted | Observed |
|---|---|---|
| `generic_impl_default_with_pending_family_call_is_instantiated_for_its_caller` | red, no instance | red in every mode: the recorded callee has no compiled instance for the call |
| `generic_impl_default_with_nothing_pending_is_instantiated_for_its_caller` | green | green in every mode |

- **The pair now measures review's mechanism:** the two differ only in
  an unused `let` holding a family call, and only the pending one loses
  its instance.
- **Target for `dev`(typecheck):** the red cell green with its control,
  a red-first module test, and the six cells of §19.51's item 1 and
  §19.25–§19.26 unchanged.

**2. The two-type refusal predates S127, is not about defaults, and the
specification already decides it.**

| Control | This build | Starting commit |
|---|---|---|
| A, the inherited default, one cluster or file | refused | refused |
| B, the impl writes the method, one cluster or file | refused | refused |
| A and B, each form its own REPL turn | 46 | 46 |
| C, one consumer | 17 | not run |
| D, consumers in later turns | 46 | not run |

- **Not a regression, not the deferral, not defaults.** A method whose
  result has a variable of its own is general once its cluster is
  finished and one type inside it.
- **§3.5.2 covers it.** Pass 2 says definitions are generalised in
  dependency order, a non-recursive helper before its callers, and each
  caller instantiates the scheme independently. The method depends on
  neither consumer. §19.53 held this open as a possible question of the
  language; with the controls read, it is the settled rule not applied
  to methods.
- **So it is a defect, older than S127, grade C,** carried on a red
  cell: a valid file refused, no wrong value. `dev`(typecheck) owns it;
  the lead is that the trait method's own signature holds one result
  variable for the cluster.
- **One confirmation from `spec`, not a ruling from the user:** that
  "definitions" in §3.5.2's Pass 2 includes an impl's methods, stated
  there in a clause. If `spec` finds the text does not decide it, the
  question goes to the user then. The defect line keeps "provisional"
  until `spec` answers. No appendix D entry.

For `test`, so the record names the real subject:

| Cell, spec §3.5.2 and §3.11.3 | Program | Expected |
|---|---|---|
| `impl_method_with_a_result_only_variable_is_used_at_two_types` | control B as a file and one `begin` | red, the same mismatch; the defect line of the default cell |
| `method_with_a_result_only_variable_is_used_at_two_types_in_later_turns_repl` | control D | green |

`default_with_a_result_only_variable_is_used_at_two_types` stays red
beside them.

**3. Row IS-1: the condition held, as far as the suite reads it.**

- **The run after it adds no failure.** Against run 52 its failing set
  differs only by `test`'s §19.51 cells, added and deleted.
- **The cells that depend on a saved impl pass:**
  `cache_restores_sibling_written_trait_impls_for_dispatch`,
  `session_starting_with_a_saved_impl_for_another_modules_pair_refused`,
  the two coherence subjects and the restart cell of §19.49.
- **Two cells named for a warm cache are red and are not this row's.**
  `sudoku_warm_serial_solve_retains_nothing` and
  `warm_cache_hit_control_carries_no_ambient_residual` were red in
  run 52, before the row, and wait on `dev`(`stdlib/`) under §19.42.
- **What `qa` did not read:** `dev`'s red-first round-trip test and its
  two plants. Review inspected the test and did not run it. The
  structural claim, that no impl shell is persisted, rests on that
  module test; the e2e cells show only that restore still works.
- **Read against §19.52's condition:** the staging write needs no
  token for a reason that is structural. The remaining sites are read
  on `dev`(`src/`)'s next round.

### 19.55 The deferral, third round: one matrix, filled red first

Read from run 53's log (9,741 run, 49 failed, none new) and the
coordinator's relay of review's re-review; nothing run by `qa`.

**Accepted from run 53.**
`generic_impl_default_with_pending_family_call_is_instantiated_for_its_caller`
is green in every mode with its control. It was red first, so it is a
measured detection of review's second finding. `fixed=S127` on it.

**Review's new case.** A generic receiver, a result decided by the
pending work, a consumer in a later cluster: `(impl T (Opt a))`
inherits `(value [self] (pick 1))`, and a later turn evaluates
`(value (Some 1))` with no annotation. By review's reading of the
source the template is published still general in its result and the
consumer gets no instance. Not executed.

**3. The matrix is the right shape, and `test` fills it before `dev`
starts.** Three rounds each fixed the corner its cell stood on and left
the next one. The rule has three axes and the suite holds four of the
eight corners, none of them laid out as a set.

| Receiver | Result | Consumer | Held today by | Expected |
|---|---|---|---|---|
| concrete | decided by the family call | same cluster | `default_result_from_an_overloaded_call_in_an_open_position_run`, loosely | green |
| concrete | decided by the family call | later cluster | `default_result_from_an_overloaded_call_is_typed_by_the_impl_repl` | green |
| concrete | independent, its own variable | same cluster | §19.53's control C, not a cell | green |
| concrete | independent | later cluster | §19.54's later-turns cell, at two types | green |
| generic | decided by the family call | same cluster | nothing | not predicted |
| generic | decided by the family call | later cluster | nothing; review's case | red |
| generic | independent | same cluster | the pair accepted above | green |
| generic | independent | later cluster | nothing | not predicted |

One helper, eight cells, in `tests/spec_07_traits.rs`, spec §7.1.5 and
§3.5.2, named `deferred_default_<receiver>_<result>_<consumer>` with
`concrete` or `generic`, `decided` or `independent`, `same_cluster` or
`later_cluster`.

- **Fixture, the same at every corner but for its axis.** The family
  `pick`; an option-shaped type inline. Receiver: `(impl T primitives/Int)`
  or `(impl T (Opt a))`. Result: the body `(pick 1)`, or an unused `let`
  of `(pick 1)` returning `[]`. Every default has pending work, so the
  result axis is the only thing that differs.
- **One consumer, at one type,** so §19.54's older two-type defect
  cannot mask a corner. The decided result is consumed with no
  annotation; the independent one is pinned to a `Vec` of `Int` at the
  consumer and reduced to a number.
- **Same cluster:** the consumer in the same file, and in the same
  `begin` at the REPL. **Later cluster:** the consumer in a second
  module that imports the first, and in a later turn at the REPL. Every
  cell runs `--run`, `--link` and the REPL.
- **Required at every corner:** accepted and evaluated, the selected
  clause's 41 or the empty vector's length. The requirement is the
  specification's, a per-impl template under §7.1.5 used by a caller
  under §3.5.2, and does not wait on `design`'s rule.
- **The existing cells stay.** The matrix is laid over them; it does not
  replace cells that were red first for their own findings.

**1. Review's case is the generic, decided, later-cluster corner,** with
the control review asked for:

| Cell | Change | Expected |
|---|---|---|
| `deferred_default_generic_decided_later_cluster` | none | red: no instance for the consumer |
| `deferred_default_generic_decided_later_cluster_annotated_result_control` | the body is `:primitives/Int (pick 1)` | green |

- **Defect line on each red corner:** `// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S127 owner=/dev`.
- **A corner that is red against a green prediction** is reported with
  its output; it joins `dev`'s targets and is not re-fixtured to pass.

**2. Whether review's case is a regression: `test` runs it on the
starting commit.** The four later-cluster corners as REPL turns, each
impl given a required method `(req [self] self)` so that build reads it.
The file forms are not run there: the starting commit refuses a default
that calls a family from a file (§19.53).

- **This build must show the same result with the added method** as the
  cell without it, or the comparison is void for that corner.
- **The starting commit prints 41 for review's corner:** an S127
  regression, fixed in wave 6.
- **It refuses there too:** older. It is still built to in this round,
  since the rule is being stated whole, but a corner left red is
  carried and does not hold the wave.

**For `design`(typecheck) and `dev`(typecheck).** `design` states the
rule across the three axes; `dev` builds to it with the eight cells and
the annotated control as targets, red-first module tests for the corners
that are red, and §19.25–§19.26 and the seven cells of §19.49 unchanged.

- **For adequacy.** Rounds one and two were each accepted on cells that
  were red first, and each acceptance was true of its corner only. This
  round is accepted on the matrix, read whole.

**Sequence.** `test`, when the tree is free: the matrix, the control,
the four runs on the starting commit, with §19.54's two cells. `qa`
reads the corners. Then `design`(typecheck)'s rule and `dev`(typecheck).

### 19.56 The registration identity: the stale pass nearly closed, an overlap found, the ungated reports

Read from run 54's log (9,756 run, 50 failed; against the run after
IS-1 the only addition was a document finding, since repaired), the
coordinator's relay of `dev`(`src/`)'s report, and `src/scheduler.rs`.
Nothing run by `qa`.

| Loop of the save cell, 2,000 runs under load | Failures |
|---|---|
| before, with the entry's own save (§19.52) | 18 |
| after, with it | 1 |
| after, without it | 0, each run with exactly one admission |

- **§19.52's mechanism is confirmed.** In the 2,000 runs after the fix,
  285 had a second admission of `text.str` and 99 discarded a stale
  report and passed. Before the fix a stale report was credited. The
  first step's role is explained: without the entry's own save there is
  one admission and nothing to be stale.
- **The one failure is the instrument working.** The debug assertion
  fired on a real overlap: the session opens `text.str`, a worker's
  drive opens, changes and closes it, and the session then displaces.
  A release build has no assertion there. `design`(int) is ruling, with
  a second gap, that the rebuild displaces before it re-registers.

**1. The ungated report paths: two this wave, the rest on an action.**

- **This wave, `refuse_failed_dependency` and
  `record_failure_dependencies`.** They are the fixed fault in the other
  direction, on the same sequence: the refused entry's pass is the stale
  one, and its report is a failure. Credited to the repaired
  registration it would leave a module that was just saved clean marked
  failed. `dev`(`src/`) writes the module test first: register, start
  the pass, register again, let the first pass report a failed
  dependency; the second registration must not be failed. Red: gated in
  the same change. Green: the test stays as the guard and `qa` records
  why the path is safe.
- **Carried, on [ACT-1132](../../sprints/actions/ACT-1132-scheduler-reports-not-gated-by-registration.md):**
  the cycle failure, the structural type refusal, the static closure and
  the two restore endings. None is reproduced and no test holds them, so
  the action is the record. Read in source: `record_cycle_failure`
  writes its flag with no check of the reporter.
- **A weakness in what was built.** The gated entry point takes an
  optional registration, and a caller passing none is not checked. The
  action asks for the structural form: a report cannot be made without
  the registration that made it.

**2. The loop must read zero again, over more runs.** One in 2,000 is
the remaining rate, and at that rate 2,000 clean runs happen more than
one time in three.

- **After `design`'s overlap rule is built:** no failure and no
  assertion in 6,000 runs of a debug build with the entry's own save.
  At one in 2,000 that outcome has a chance of about one in twenty.
- **And a module test for the overlap,** red first: the session's open,
  a worker's open, change and close, then the displacement. The loop
  measures a rate once; the test is the guard.
- **Then the cell's `fixed=S127` is true** and `test` replaces §19.52's
  comment with one line naming the module tests.

**3. ACT-1127's condition, site by site.**

| Site | Basis | Reads |
|---|---|---|
| the discard of a refused turn | one-step removal; module test red first; 24,000 clean runs | met |
| the writer for a module with no table | module test red first | met |
| the rebuild's displacement | the opener's token | met for order; open on displacing before re-registering |
| live publication | the token | met |
| a superseded token | compare-and-set close; a detection row that panics in a debug build | met, as measured in debug builds only |
| preamble and docstring edits | the bracket; rows with plants, session locked | met |
| startup recovery of an entry that never compiled | divergence recorded; module test red first | met |
| impl shell staging, rollback and removal | row IS-1, nothing persisted | met, resting on `dev`(types)'s round-trip test, which `qa` has not read |
| the session and a worker opening one module | the assertion that fired in the loop | open |

- **The action stays open on two sites,** both with `design`(int). It
  does not wait on ACT-1132, which is the stale-report class and not
  the snapshot class.
- **For adequacy.** Every new row has a plant with a negative leg, by
  `dev`'s report; review is re-reading. `qa` accepts the rows on
  review's result and reads the plants' output for the two rows that
  carry ACT-1127: the superseded token and the overlap.

### 19.57 The matrix read whole; review's four findings on the `src/` round re-split

Read from `test`'s report and set difference (9,767 run, 61 failed:
three new defect cells, nine sandbox-only) and review's re-check of the
`src/` round; nothing run by `qa`.

**A. The matrix.**

| Receiver | Result | Consumer | `--run` | `--link` | REPL | Starting commit, later turns |
|---|---|---|---|---|---|---|
| concrete | decided | same | green | green | green | |
| concrete | decided | later | green | green | green | 41 |
| concrete | independent | same | green | green | green | |
| concrete | independent | later | green | green | green | 0 |
| generic | decided | same | green | green | red | |
| generic | decided | later | red | red | red | 41 |
| generic | independent | same | green | green | green | |
| generic | independent | later | green | green | green | 0 |

The annotated control is green in every mode.

- **One fault, in one row pair: a generic receiver whose result the
  pending work decides.** Six corners hold. The receiver axis and the
  result axis each pass alone and fail together.
- **An S127 regression, fixed in wave 6.** The starting commit prints 41
  for the later-cluster corner and this build refuses it, with the same
  result when the impl carries a required method.
- **The refusal is an ambiguous result, not a missing instance.**
  Review predicted the second from source. The cells assert neither;
  `dev` finds the mechanism.
- **The REPL-only red is not shown to be a divergence, and is probably
  the later-cluster fault.** In the file the consumer is `main`, a
  definition of the cluster. At the REPL it is the last expression of
  the `begin`, which the session compiles as its own frame after the
  definitions. The two legs differ in mode and in where the consumer
  sits, the confound of §19.48 again, and `qa`'s fixture again.
- **One cell separates them, for `test`:**
  `deferred_default_generic_decided_consumer_defined_in_the_begin_repl`,
  the same `begin` with `(defn use [] …)` holding the call, and `(use)`
  as a later turn required to print 41. Green: one fault, and the red
  REPL leg is the later-cluster corner by another route. Red: the REPL
  differs from a file on the same cluster, and `dev`(`src/`) is asked
  why.

**`dev`(typecheck)'s target set,** built to `design`(typecheck)'s rule
in `design/typecheck/traits.md`:

- **To turn green:** `deferred_default_generic_decided_later_cluster` in
  every mode and `deferred_default_generic_decided_same_cluster` at the
  REPL.
- **To stay green:** the other six corners and the annotated control;
  the pair of §19.54; the seven cells of §19.49 with the explicit-impl
  control; §19.25's and §19.26's home-capture cells.
- **Red-first module tests** for the two red corners.
- **Not targets, carried red:** the two two-type cells of §19.54,
  `default_with_a_result_only_variable_is_used_at_two_types` and
  `impl_method_with_a_result_only_variable_is_used_at_two_types`, and
  the two plain-function cells of §19.53. A change that turns any of
  them green is reported, not assumed.

**§19.54's cells are accepted:** the explicit method at two types is red
in every mode and the later-turns control prints 46.

**B. Review's four findings, re-split.**

| Finding | Class | Disposition |
|---|---|---|
| 1. A generation left open strands the object wait; `/quit` can hang | introduced by this wave's bracket | this wave |
| 2. A restored load's ending discards a pending re-registration | older; from source | a module test this wave; the fix with it if it is the dispatch the other two endings already make |
| 3. The rebuild and a worker's publication overlap | ACT-1127's open site; one in 2,000 measured | this wave |
| 4. Failure dependencies and cycle failure written by an unwinding stale attempt | older; review's window is S127's refuse-then-repair sequence | this wave, both, as one gate |
| 4. Refusal records, structural type refusal, closure memo | older; from source, no window given | [ACT-1132](../../sprints/actions/ACT-1132-scheduler-reports-not-gated-by-registration.md) |

- **§19.56 is corrected on two points.** It carried the cycle failure;
  review shows it is written at the same site as the failure
  dependencies and in the same window, so the two are one change. And it
  carried the restored-load ending with no test; a load that credits
  restored contents over a save could run old code, grade B if it is
  reachable, so it gets its test now.

Evidence for what stays, all red first:

| Finding | Module test, `dev`(`src/`) | End to end |
|---|---|---|
| 1 | a generation left open with regeneration skipped, an outstanding object claim completing on the older generation; the object wait must return | `test`: `quit_after_an_edit_that_skips_regeneration_exits`, a session locked by a failing file, the edit that takes the bracket, then `/quit`; the process must exit inside the harness limit. Not predicted |
| 2 | claim a restore, register again while it is working, publish the restored claim; the second registration must be dispatched and its source win | none; the window is internal |
| 3 | §19.56's overlap test | §19.56's loop: none in 6,000 debug runs |
| 4 | an attempt fails on a cycle, the module is registered again, the first attempt finishes unwinding; the second registration holds neither its dependencies nor its cycle flag | the save cell, by the loop |

- **Finding 1's module test must also show what the bracket was for:**
  nothing written. Review's point is that the earlier tests checked only
  that half.
- **A test for finding 2 that is green** is kept as the guard, and
  review's reading returns to review.

**Whether this stream is still bounded.** Five rounds on the snapshot
and registration rules have each closed their findings and met new
required ones.

- **What must land in S127 is three things:** finding 1, because the
  wave introduced it; finding 3, because ACT-1127 and the save cell's
  `fixed=S127` wait on it; finding 4's pair, because it sits on the
  sprint's own sequence.
- **It is bounded if `design`(int)'s ordering rule settles findings 1
  and 3 together and the next review raises nothing required.**
- **If the next review raises a new required finding in this stream,
  `qa` recommends the trade-off go to the user:** stop there, carry
  ACT-1127 with its remaining site named, and mark the save cell as not
  fixed in S127. The alternative, a sixth round, has no evidence behind
  its estimate.

### 19.58 The deferral rule accepted on the matrix; a type-dependent family call; one hang

Read from run 55's failing set (9,773 run, 48 failed, none new),
review's re-check of the typecheck round, and `test`'s run for §19.57
(9,775 run, 58 failed and one timeout). Nothing run by `qa`.

**The matrix is green at all eight corners and the control,** in every
mode, and review closed its finding. With §19.57's target set read:

- **Turned green:** `deferred_default_generic_decided_later_cluster` and
  `deferred_default_generic_decided_same_cluster`. Both were red first;
  the regression of §19.57 is fixed. `fixed=S127` on both.
- **Stayed green:** the six corners, the annotated control, §19.54's
  pair, §19.49's cells, the home-capture cells.
- **Turned green without being a target:** the two two-type cells of
  §19.54. Review traced it: each consumer now gets fresh result
  variables. The older defect of §19.54 is fixed with the regression,
  and its cells take `fixed=S127`. The confirmation asked of `spec`
  there is no longer needed for a cell; it stays worth a clause.
- **Still red and carried:** the two plain-function cells of §19.53.
- **`deferred_default_generic_decided_consumer_defined_in_the_begin_repl`
  prints 41,** so §19.57's REPL-only red was the later-cluster fault by
  another route. One fault, no divergence.

**A. Review's new finding: a family call whose argument is the generic
receiver's own variable.**

```clojure
(deftrait T (value [self] (match self [None 0 (Some x) (pick x)])))
(impl T (Opt a))
```

The cluster refuses `(pick x)` as ambiguous; `design`'s step 8 says each
instance's recheck decides it.

- **The matrix never held this.** Its decided result is `(pick 1)`, an
  argument of known type. `dev`'s module test for the open row calls a
  family selected by arity. Neither needs a type that only an instance
  supplies.
- **4. The open row's evidence claim is narrowed to that:** an open item
  selectable without the instance's type is measured; one that needs it
  is not, and is refused. `design`(typecheck) corrects the row in
  `design/typecheck/traits.md` to what is built, pending the run below.
- **It is not clear the language requires it.** The specification's
  rule for default methods instantiates a default per impl, against
  that impl's target type (spec §7.1.5). Here the target is
  `(Opt a)`, and at that type `(pick x)` has nothing to choose a clause
  by: the case of §19.50's retired control, `(defn v [x] (pick x))`,
  which both builds refuse and the language means them to. Acceptance
  would mean a generic impl's default is typed again for each concrete
  instance. `design` says so; the specification does not.

**1–3. One run decides the regression, and then the question's owner.**
For `test`, as REPL turns on both builds, each impl with a required
method so the starting commit reads it, then `(value (Some 1))`:

| Program | Reads |
|---|---|
| the inherited default above | the subject |
| the impl writes `value` with the same body | whether a default differs from a written method |

- **The starting commit prints 41 for the default:** it worked, S127
  broke it, and `dev`(typecheck) fixes it in wave 6 against a red cell
  `qa` allocates then.
- **Both builds refuse it:** not a regression and not carried as a red
  cell. A cell requiring acceptance would assert a rule the
  specification does not state. `qa` puts one question to `spec`:
  whether a default inherited by a generic impl is typed once at the
  impl's target or again for each concrete instance. Step 8's text
  says "not built" for this row until it is answered.
- **The default and the written method differ on this build:** reported
  to `qa` before anything else; the two should agree under either rule.
- **No cell is written yet.** `test` reports the four outputs.

**B. `test`'s two cells are accepted.**
`quit_after_an_edit_that_skips_regeneration_exits` was never red: an
outstanding claim cannot be forced from outside the process. It is an
observer, asserted and not measured, and `dev`(`src/`)'s module row is
the guard for review's finding 1.

**C. The timeout is intake.**
`a_held_home_holds_back_only_its_own_rollbacks`, a module test in
`src/worker/impl_shell_tests.rs`, hung past ten seconds once and passed
alone. In the three earlier runs read it took under 20 ms.

- **A hang is not slowness.** The test parks two threads on table
  guards and then waits for the session to settle. A wait that does not
  return is the symptom of review's finding 1, in the code this wave is
  changing, and a first occurrence.
- **Attributed to `dev`(`src/`), mechanism unknown.** It may be the
  product's wait or the test's own choreography; nothing read tells
  them apart. IS-1 removing the home token from rollback is a lead, not
  a finding.
- **Owed with the final round:** the test looped under load, 2,000
  runs, with the stacks of every thread captured at a timeout, on the
  tree before and after this round. No hang in 2,000 after, with a
  cause named for the one seen, closes it. Hangs after the round, or no
  cause, and it joins §19.57's trade-off as an open item of this
  stream.
- **Grade:** unknown until the stack reads. A product wait that can
  strand is a session that cannot quit.

**The failing set of `test`'s run.** Fifty-eight and the timeout: nine
sandbox-only, a document finding since repaired, and the standing set
of run 55.

### 19.59 The final ACT-1127 round: the overlap closed, the hang explained, three residuals placed

Read from run 56's log (9,783 run, 48 failed, run 55's set), the loop
summary and the captured stacks in the scratchpad, the changed tests in
`src/`, and the coordinator's relay of `dev`(`src/`)'s report. Nothing
run by `qa`. Review's re-check is still out.

**1. ACT-1127 and the save cell close on a clean review, with one thing
owed first.**

- **The loop reads zero in 6,000,** a debug build with the entry's own
  save. §19.56 asked for that number. Every run shows one admission and
  one pass, where 285 of 2,000 had a second admission a round ago: the
  rebuild now holds its registration against the parent's drive, so the
  interleaving does not arise. The loop therefore no longer exercises
  the overlap; the module row does.
- **The rows are in the tree and pass in run 56:**
  `a_rebuild_holds_its_registration_against_the_parents_drive`,
  `an_edit_whose_save_fails_ends_the_object_wait_unwritten` (renamed in
  S130 from `an_edit_whose_regeneration_declines_…`, when the save
  replaced the regeneration),
  `a_restore_published_after_a_re_registration_dispatches_its_source`,
  the two record rows, and the row that panics on a table displaced
  under a closed generation.
- **Owed: the plants' output, kept where it can be read.** §19.56 said
  `qa` would read it for the two rows that carry the action. No
  transcript of this round's plants is in the scratchpad, only the
  binaries. `dev`(`src/`) reruns the plants for the rebuild row and the
  displaced-table row and keeps the output; `qa` reads that each fails
  on its own assertion and not on something earlier.
- **`dev`'s note on the rebuild row is accepted:** its plant
  discriminates the admission only, and the stale publication and the
  close count are held by the earlier row.
- **§19.56's site table, now:** every site met, the two open ones by
  the rebuild row and the clean loop. `qa` deletes the action when
  review is clean and the two transcripts read.
- **The save cell's `fixed=S127` is then true.** `test` replaces
  §19.52's comment with a line naming the module rows.
- **§19.54's unread item is read:** the plant log for row IS-1 shows
  the round-trip test panicking under both plants.

**2. The held-home hang is the fixture, and the fix is accepted.**

- **The stacks say so.** In the capture read, one holder thread sits on
  its guard waiting for release, the second is parked in the table
  map's exclusive shard lock, and the test waits for the second to
  report. The second `get_mut` is for a different module in the same
  shard.
- **The rate agrees.** Two names landing in one of 64 shards predicts
  about 31 hangs in 2,000; 41 were seen. After the fixture picks a name
  in another shard, none in 2,000.
- **Not review's finding 1.** No product wait is in any blocked stack.
  §19.58's intake is closed as a test fault.
- **What it shows about the product, unread:** a guard on one module's
  table holds every module in its shard. The row's claim, that a held
  home holds back only its own rollbacks, is true of the fixture and
  false for about one pair of modules in 64. Whether the product's
  drain tries the lock or waits on it decides between a rollback
  deferred a little longer and a thread blocked behind an unrelated
  module. `design`(int) reads which and says so beside the rule; no
  cell until then.

**3. `dev`'s residuals.**

| Residual | Placed |
|---|---|
| a load claim won before the hold continues, and a failed read fails the held registration | [ACT-1132](../../sprints/actions/ACT-1132-scheduler-reports-not-gated-by-registration.md): a failure reported, no hang and no wrong value |
| `release_rebuild`'s "no longer current" answer is not acted on | ACT-1132: `design`(int) states what the caller owes |
| a caller passing no registration is unchecked | ACT-1132, already |

None is wave 6 work.

- **The design mismatch is the safe direction.** Recording divergence
  removes the stored metadata and object where §7.7 said the earlier
  bytes stay. The cost is one cold rebuild; the row asserts that no
  metadata holds the edit, which is the property. `design`(int)
  corrects the text.

**Whether the stream is bounded (§19.57).** This round closed its
findings with nothing new from `dev`. The condition stands for review's
result: a new required finding goes to the user as the trade-off.

### 19.60 After the user's ruling on the last two findings: the save cell, the per-instance question

Read from review's output, `test`'s four transcripts for §19.58 and the
coordinator's relay of the user's ruling of 2026-12-10. Nothing run by
`qa`.

**The ruling, as it bears on evidence.**

- **Fixed in wave 6:** a late stale publication asserts before it is
  rejected by its registration. `dev`(`src/`) reorders, with a row red
  first. `qa` reads it in the next run.
- **Carried:** a cached load can claim a module between the rebuild's
  settle wait and its hold. Its record is a module row by `dev`(`src/`),
  failing and not ignored, with
  `// defect: class=<nearest in tests/AGENTS.md> locus=src/scheduler.rs found=S127 owner=/dev`
  and [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md)
  named beside it. `qa` rewrote that action to this one site; what it
  was filed for is closed.
- **§19.57's condition is discharged.** The new required findings went
  to the user, who chose.

**1. The save cell's `fixed=S127` holds.**

- **What the cell was written for is fixed,** and what made it
  intermittent is fixed: the stale pass, 18 in 2,000 before and none in
  6,000 after, with the interleaving itself no longer arising.
- **The carried site is another window and needs another ingredient,** a
  cached load in flight. The cell's fault kept its rate with the cache
  off (§19.52), so it was never that window.
- **The cell is the carried site's falsifier, not its repro.** If it
  goes red again, the trace says whether a load claim was in flight.
  `test` replaces §19.52's comment with one line naming the module rows
  and that reading.

**2. The plant transcripts have not arrived.** The directory named for
them does not exist yet. §19.59's condition stands for the rebuild row
and the displaced-table row; the reorder row's red-first output can go
in the same place. No decision in this section waits on them; the
action stays open by the ruling either way.

**3. The type-dependent family call: both builds refuse both forms.**

| Program, `(impl T (Opt a))` with `(pick x)` on the payload | Starting commit | This build |
|---|---|---|
| the inherited default | refused at the impl, ambiguous call to `pick` | the same |
| the impl writes the method | refused, the same | the same |

- **Not a regression, and the default and the written method agree.**
  No red cell (§19.58).
- **It goes to `spec`, as a boundary to state, with the built answer
  proposed.** Nothing in the record asks for the other behaviour except
  one row of `design`'s step 8, which was never built. The question:

  > A generic impl, `(impl T (Opt a))`, inherits a default whose body
  > calls an overloaded function on a value of type `a`. §7.1.5 says a
  > default is instantiated per impl, against the impl's target type.
  > Is the body typed once, at `(Opt a)`, where the call has no clause
  > to choose and is refused at the impl as it would be in a function
  > and as it is when the impl writes the method itself? Or is it typed
  > again for each concrete instance, so that `(Opt Int)` selects the
  > `Int` clause? Both builds do the first. Proposed sentence for
  > §7.1.5: "For a generic impl the template is instantiated once, at
  > the impl's target type with its variables unknown; a body that
  > needs one of them known, such as a call that selects a clause by
  > it, is refused at the impl."

- **If `spec` finds the text already says the first,** it adds the
  sentence and nothing goes to the user. If it finds the text silent,
  the user rules; the second answer would be new work, not a fix.
- **Cells, once the sentence is written,** for `test`:
  `generic_impl_default_with_a_type_dependent_family_call_refused_neg`
  and its written-method twin, each one error at the impl naming `pick`,
  every mode. Green expected. Until then nothing is committed.
- **`design`(typecheck)** marks step 8's open row as built for a call
  selectable without the instance's type and refused otherwise.
- **One observation, not allocated.** The starting commit's message
  says which impl and method did not conform; this build's says only
  "ambiguous call". Whether that context was dropped on purpose in S127
  is for `dev`(typecheck) to say.

### 19.61 The ACT-1127 stream closes for S127: fixed sites credited, one site carried on a red row

Read from run 57's log (9,786 run, 49 failed; the one addition is the
carried row), the three plant transcripts in the scratchpad's
`plants-final` directory, and the row in source. Nothing run by `qa`.

**1. The plants read, and the fixed sites are credited.**

| Row | Plant | The row fails on |
|---|---|---|
| `a_rebuild_holds_its_registration_against_the_parents_drive` | the old order | its first assertion: "the rebuild held no registration" |
| `a_mutation_under_a_superseded_token_fires_its_assert` | the assertion removed | "test did not panic as expected" |
| `a_stale_publication_resuming_after_a_fresh_close_is_refused` | the old order | the worker panics "a publication under a closed generation" and the row reports that the stale publication asserted |

- **Each fails on its own clause,** none on setup. With the rows of
  §19.47, §19.56 and §19.59, every site of §19.56's table is measured
  or structural, and the instruments are shown to detect.
- **The late stale publication is fixed.** Its row and the negative
  leg, `a_paused_publication_of_the_current_registration_publishes`,
  pass in run 57.
- **§19.59's condition is met.**

**2. The carried row is an adequate record and an inadequate guard for
the fix.** `a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild`
is red in run 57 on "the claimant's failure replaced the rebuild's
outcome".

- **What is real in it:** the hook wins a load claim through the
  scheduler's own call between the settle wait and the hold, and the row
  asserts that it won. The window is reachable; review had it from
  source only.
- **What is stood in:** the claimant's failing prologue, by a direct
  `fail_generation`. The row shows that a failure reported during the
  hold replaces the rebuild's outcome. It does not show a claimant
  reaches that call.
- **Enough to carry on.** The defect is the reachable window and what a
  report does inside it, and the row has both.
- **Not enough to close on.** A repair inside the claimant would leave
  this row red, and a repair that only gates this call would turn it
  green with the claimant's real path unexercised. The action's closing
  condition asks for the stand-in to become a claimant on its own
  thread, paused by a hook.
- **Attribution:** `dev`(`src/`), class `claim-before-hold`, added to
  the vocabulary in `tests/AGENTS.md` since no listed class fits a wait
  and a hold taken as two operations.

**3. The stranded wait gets no row now.** One red record for the site is
enough under the ruling, and a red row for a wait that does not return
would spend its timeout in every suite run.

- **The leg is held by the action instead,** which names it and will
  not close without a row for it, red before the fix.
- **Its falsifier is observable from outside:** a session that does not
  exit on `/quit` after a save.

**4. [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md)
names the row as its record** and states the two-part closing condition.

**The stream, as S127 leaves it.**

- **Closed, each on a row red first:** the refused turn's discard, the
  metadata writer, the rebuild's order, live publication, a superseded
  token, preamble and docstring edits, startup recovery, the stale
  pass and its records, the restored claim, the late stale publication.
  Structural: impl shells out of the persisted table.
- **Measured once:** 0 in 24,000 and 0 in 6,000 on the two loops.
- **Carried:** the load claim before the hold, on its row and ACT-1127;
  five pass-owned paths and two of `dev`'s residuals on ACT-1132.
- **Asserted, not measured:** the two e2e observers written after their
  fixes (§19.50, §19.58).
- **For `design`(int), unread by `qa`:** whether a table guard holding
  its whole shard can block the drain (§19.59).

**From `spec`.** §7.1.5 now says a generic impl's default is typed once
at its target type, decided from existing text. `test` writes §19.60's
two refusal cells; `qa` cites them on that sentence at wave 6's re-mark.

### 19.62 The runner moved: citations repaired; the restored diagnostic's adequacy

Read from the coordinator's relay of `dev`(`stdlib/`)'s report (run 59:
9,788 run, 32 failed, from 49), run 58's failing set, and the restored
diagnostic's code and tests in the typecheck crate. Nothing run by `qa`.
The cell-by-cell read against §19.42 waits for `test`'s run.

**1. Four citations repaired.** Three places in the S123 plan and one
in this plan's own record of platform row 1018 named the runner under
`testing`. They now name `stdlib/test-runner.cl` and `stdlib/test-runner/test.cl`,
each saying it was under `testing` at the time. The document checker
reads no finding.

**2. The restored diagnostic is adequate with one leg added, and needs
no independent review.**

- **What changed:** a refusal raised by the cluster's drain inside a
  held impl method's body is wrapped as it was at the sprint's start,
  naming the trait, the implementing type and the method. One helper,
  one caller.
- **Its evidence, by `dev`'s report and read in source:**
  `a_drain_refusal_in_an_impl_body_names_the_impl_and_method`, red
  first, for the inherited default and the written method;
  `a_drain_refusal_outside_impl_bodies_is_not_attributed_to_an_impl`,
  the negative leg, with a held method beside the plain function; two
  plants. Run 58's failing set is run 57's.
- **Why no review:** the change alters a message and no judgment. A
  wrong result here is a misleading diagnostic, which the legs below
  observe directly.
- **The leg it lacks, for `dev`(typecheck):** two impls held in one
  cluster, the refusal in the second one's body. The message names the
  second. Without it, a wrapper that takes the first held method passes
  both tests.
- **End to end, for `test`:** §19.60's two refusal cells each assert
  that the one error names the trait, the type and the method as well
  as `pick`. They are being written now; this is one clause more.

**The runner move, before the read.**

- **Group 1:** twenty-nine green. The three `exemplar_web` cells are
  among them, which settles §19.53's correction: they were group 1 and
  never sandbox-only.
- **Twelve red on the old path:** eleven recipe cells and the citation
  check. They are `test`'s §19.42 rewrites; the citation check should
  already be green on the repairs above.
- **`stdlib_all_public_modules_compile_and_run` stays red** until `test`
  gives it §19.42's exclusion and REPL leg.
- **Unread: the two warm-solve cells' counts.** They are green, and
  §19.42 asks that `sudoku_warm_serial_solve_retains_nothing` read zero.
  `qa` reads the number in `test`'s run.
- **No review of the move** is asked for: it is a rename, and the read
  is cell by cell.
- **A lead, not this sprint:** `run-all` taking module names. It would
  change REPL §16.3 and is `spec`'s question (§19.42).

### 19.63 The run after the runner move, read against §19.42; three cells asked too much

Read from `test`'s report, its delta against run 59, its clause map and
the full log (9,797 run, 34 failed, sandboxed; twelve network and
reactor cells pass in the run outside it). Nothing run by `qa`.

**§19.42's table, row by row.**

| Row | Required | Read |
|---|---|---|
| the cells red on the runner's refusal | green, or red on their own clause | none is red. The nineteen unchanged reds are all of other groups (below) |
| `sudoku_warm_serial_solve_retains_nothing` and its control | each reaches its count; the subject reads 0 | both pass; the subject's assertion is that the retained count equals 0. `fixed=S127` is on its line, for 1018 |
| `exemplar_web`'s server cells | green is membership | all three pass outside the sandbox; group 1 |
| `regression::wave6_run_tests_batched_html_completes_without_crash` | the same | passes; group 1 |
| the recipe cells and the citation check, red on the old path in run 59 | rewritten | thirteen green, with the recipe's empty-discovery and planted-assertion controls |
| `stdlib_all_public_modules_compile_and_run` | an exclusion for the runner under `--run` and `--link`, and a REPL leg | green, with both |

- **Group 1 is closed.** §19.27 counted thirty; `qa` did not re-derive
  the list name by name, and reads instead that no cell of the run fails
  on the runner's refusal except the one written to.
- **The nineteen unchanged reds:** ten of condition 55, carried; two
  capacity; two deep release; the two plain-function cells of §19.53;
  the two baselines that wait on `arch`'s regeneration; the carried row
  of ACT-1127.

**The nine new cells.** Six green: the isolated-module pattern, its
restart, the REPL control, the missing-root refusal, the narrow
`testing` regression, and the old path refused. All nine were written
after the move, so the green ones are asserted and not measured. The
narrow regression's detection is every group 1 cell, red on this cause
since wave 3 (§19.42).

**The three red clauses are `qa`'s rows asking more than the
specification does. None goes to `dev`.**

**1. `entry_importing_the_runner_module_refused_neg`: the import chain.**

- **What §19.42 required:** the chain from the entry, citing "spec §8.3
  chained diagnostic". The sentence is §8.5.4 item 5, and it asks for a
  diagnostic naming the failed module and its underlying error.
- **What is built:** located in the runner's file, naming
  `test-runner/run-all`, `discover-tests` and the REPL, in all four
  legs. That is the failed module and the underlying error.
- **The chain was never built for this refusal.** Every group 1 red
  since wave 3 showed this same text.
- **For `test`:** the cell drops the entry and scratch file clause and
  asserts instead that the diagnostic names the module `test-runner`.
  Green expected.
- **A usability finding, filed:** through a scratch module the user is
  shown a library file and nothing of their own.
  [ACT-1133](../../sprints/actions/ACT-1133-repl-only-refusal-does-not-name-the-importing-module.md),
  advisory, to `dev`(`src/`).

**2 and 3. The two §7.1.5 refusal cells: the location.**

- **§19.60 wrote "one error at the impl".** `test` read that as the
  impl's first character. The specification's new sentence says the
  refusal happens at the impl, which is when and in whose name, not
  which character. §19.24 made the same correction once already.
- **What is built is the better answer:** the error is located on the
  `pick` call, in the trait's declaration for the inherited default and
  in the impl for the written method, and its message names the trait,
  the target and the method.
- **For `test`:** both cells assert the location of the `pick` call and
  keep every other clause. Green expected. Nothing is batched with
  `dev`(typecheck)'s two-impl leg.
- **`fixed=S127` does not apply;** these are cells of a boundary, with
  no defect line.

**The evidence limits `test` states are accepted as stated.** The
location and chain clauses fired on real output; the other clauses of
the new cells have no red behind them.

### 19.64 Wave 6 accepted; the band re-marked; filings disposed

Read from the acceptance run on the final tree, outside the sandbox:
9,798 run, 9,779 passed, 19 failed, 1 skipped. Nothing run by `qa`.

**1. Wave 6 is accepted.** Every red traces to a record that names its
owner.

| Reds | Count | Record | Owner |
|---|---|---|---|
| `tests/s127_impl_fixed.rs`, the impl-fixed trait variable | 10 | [ACT-1134](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1134-build-the-impl-fixed-trait-variable.md), filed now; specified in S127, built later by the user's decision | `dev`, after `design`(typecheck) |
| `module_capacity_diagnostic_is_located_at_the_exceeding_definition`, two modes | 2 | defect line; [ACT-1128](../../sprints/actions/ACT-1128-generated-definition-chain-compile-cost.md) | `dev`(`src/`) |
| `long_list_release_does_not_exhaust_the_stack`, two modes | 2 | defect line, class `value-depth-stack-exhaustion` (§19.41) | `dev`(backend) |
| `function_result_from_an_overloaded_call_is_typed_…`, two cells | 2 | defect line (§19.51, §19.53); older than S127 | `dev`(typecheck), on `design`'s drain order |
| `a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild` | 1 | defect line; [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md) | `dev`(`src/`) |
| `public_api_check_runs_against_every_baselined_crate`, `platform_repr_c_field_order_frozen` | 2 | the phase checkpoint's baseline regeneration, under way | `arch` |

- **The ten had no record naming an owner** until this section. They are
  unbuilt specification, not defects, so they carry no defect line; the
  action is their record.
- **The last two are expected red until `arch` regenerates** and
  compares the diff with its approved batches. A line outside a batch
  stops the checkpoint; that judgment is `arch`'s.
- **Since §19.63:** the three narrowed cells pass, and
  `dev`(typecheck)'s two-impl leg is in, red under the plant that takes
  the first held method.
- **Not re-run by `qa`,** and not re-read cell by cell beyond the
  failing set and the cells cited on the band below.

**2. The band, re-marked in place.**

| Row | From | To |
|---|---|---|
| spec §3.1, the scalar types | S127-Q6 not built | the three `s124_trait_scalar_unimported_return_*` cells, green; partial only for condition 55 |
| spec §3.5.2 | Tested+Neg | partial: an impl's methods under Pass 2 cited, three cells; the renamed-method order cells cited; **nonconforming, carried** for a function whose result comes from an overloaded call |
| spec §3.9.2 | | the declared-bound cells of §19.31 cited |
| spec §7.1, the trailing element | S127-Q6 not built | green; the impl-fixed clause stays nonconforming on condition 55 |
| spec §7.1.5 heading | nonconforming to S127-Q6 | fourteen S127-Q6 cells and four template cells cited; partial only for condition 55 |
| spec §7.1.5, the generic-impl sentence `spec` added | none | Tested+Neg, four cells; the two refusals marked as asserted |
| spec §7.3, impl coherence | nonconforming | Tested+Neg, six cells, with the user's ruling that a REPL session is one program |
| spec §9.6.1 | | the kept-macros diagnostic and its control cited |
| spec §12.3, two rows | red in setup; count unread | Tested: the warm solve retains nothing |

- **Left as they stand, and why.** The condition 55 rows: still true.
  The rows that say registration is "uncovered" under condition 51:
  written at phase 3 and re-marked where wave 3 covered them; the rest
  were not re-assessed in this pass. Spec §8.6.7's heading: it defers
  to §7.3, which now carries the cells. The private-name rows of §8.7.3:
  their one stated gap, the bare name in a submodule with no import,
  still has no cell. The `deftrait` echo: the user ruled no change.
- **Not cited on the band:** the runner-pattern cells of §19.42. They
  sit under the standard-library conformance exception, which carries
  no language authority.
- **Every cell cited on a re-marked row passes in the acceptance run,**
  checked by script, except the three cited as failing.

**3. Filings.**

| Filing | Disposition |
|---|---|
| ACT-1127 | open, rewritten to its one carried site (§19.60, §19.61); verified against `src/scheduler.rs` |
| ACT-1128 | open, carried: the capacity diagnostic and the cap |
| ACT-1132 | open, carried: four pass-owned paths and two residuals (§19.57, §19.59); verified against `src/scheduler.rs` |
| ACT-1133 | open, new, advisory (§19.63) |
| ACT-1134 | open, new: condition 55's record |
| ACT-1129, ACT-1130 | closed earlier in the sprint and deleted (§19.40, §19.28) |
| ACT-1124, to `qa` | open and still S127's: the user placed it in the clean-up step, not in phase 5. Opened: its request names roughly 1,200 heading annotations, and this section's re-marks are nine more edits of that kind |
| ACT-1123, to `qa` | open, deferred with reason: a dotted member through a re-exporting module was not in S127's scope and nothing this sprint touched it. Opened: it still asks for a cell or a classification, and has neither |
| ACT-0962, ACT-1022, to `qa` | open, older than S127 and untouched by it |
| ACT-0985, from `qa` to `spec` | open with `spec`; S127's cells for a head named like a constructor (§19.24) do not answer its question |

**4. What S127 settles in evidence, for the user.**

- **Measured, each on a cell or row that was red first:** private names
  and submodules (condition 49); registration of overlapping names
  (51); parent-declared modules and the load drive (52); generalisation
  in dependency order (54), now for an impl's methods too; a default
  body's names resolved in the trait's module (S127-Q5) and an undefined
  one refused at the declaration (S127-Q6); impl coherence across
  modules, with a REPL session as one program; the kept-macros
  diagnostic; host-side release of platform arguments (1018), with the
  warm solve reading zero; depth-independent release in the intrinsics;
  the test runner out of `testing`; and ten sites of the snapshot and
  registration rules, two of them also by loops reading 0 in 24,000 and
  0 in 6,000.
- **Structural:** impl shells are not persisted; a rebuild holds its
  registration.
- **Asserted, not measured,** because the cells were written after the
  behaviour: the runner-pattern cells; the generic-impl refusals; the
  restart and quit observers; the e2e cells of §19.23 to §19.26 and
  §19.32. The debug assertion on a superseded token detects in debug
  builds only.
- **Carried, each on a failing test or an action:** the impl-fixed
  trait variable, specified and unbuilt, ten cells; the load claim
  before a rebuild's hold, one site; four ungated scheduler records;
  the capacity diagnostic; deep release through generated drop code; a
  function result from an overloaded call, older than S127.
- **Unread by `qa`:** whether a table guard holding its shard can block
  the drain, with `design`(int); `dev`(types)'s round-trip test beyond
  its plant log.

### 19.65 Phase 6a intake: two audit leads, the sample harness, the constrained helper, REPL §4.1.11

Read 2026-12-10, from source and from the wave 6 acceptance log. `qa` ran
nothing.

**1. Audit leads R1 and R2** ([platform audit](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/audits/cranelisp-platform-s127.md),
"Findings and proposed routing").

Both are suspected defects whose mechanism is read from source and not
observed. Both are older than S127: the S127 diff does not touch nullary
emission or the ADT wrapper, and row HF-1 changed which allocator frees a
block, not how many blocks a drop frees. Neither is a Phase 5 shortfall.
Both are reproduced now, by `test`, on one fixture.

| | R1: nullary value across the boundary | R2: last-owned parent with a heap child |
|---|---|---|
| Opened | `emit_adt_construct` in `crates/cranelisp-backend/src/compiler/apply.rs` returns the tag as an integer for an empty field list; `read_tag`, `inc_rc` and `dec_rc` in `crates/cranelisp-platform/src/adt.rs` and `lib.rs` dereference the value unconditionally; `construct` always allocates | `dec_rc` in `crates/cranelisp-platform/src/lib.rs` frees the one block; the host-free row in `design/arch/platform-interface.md` says the callback releases nothing the block refers to |
| Predicted | Tag read: a read at address tag + 16. Release by the documented capture: an atomic write at address tag + 8. Returning a constructed nullary: a heap pointer where the program expects a tag, so a wrong match arm | The child's block stays live after the program ends: the host ledger reads one block over |
| Requirement | Spec §12.1.4 for the representation. Whether a platform function must accept a sum-typed parameter is the platform interface's to state. If `test` finds no statement, it reports that and does not invent one | Spec §12 memory rule 1: a heap value is freed when nothing reaches it |
| Falsifier | The crossing returns the right tag and exits cleanly: an adaptation exists and the audit's reading missed it | The ledger balances: something visits the fields |

Cells, for `test`, in a new e2e file of its naming (not yet written), `--run`
only (mode is not the variable). The fixture is one new platform beside
`platforms/shapes`, with `Shade` (`Red`, `(Tint [:primitives/Int v])`),
`Named` (`[:primitives/String label :primitives/Int n]`) and `Boxed`
(a product whose one field is a `Named`).

| Cell | Program | Requires |
|---|---|---|
| `nullary_argument_tag_read` | `Red` to a function that reads the tag and does not release | result 0, clean exit |
| control `data_argument_tag_read` | `(Tint 5)` to the same function | result 1. Result only: this function leaks the block by construction |
| `nullary_argument_released_by_capture` | `Red` to a function that takes it with `into_owned_consuming` and reads the tag | result 0, clean exit, ledger balanced |
| control `data_argument_released_by_capture` | `(Tint 5)` to the same function | result 1, ledger balanced |
| `nullary_result_constructed_by_platform` | a function returning `construct(0, &[])`; the program matches it | the `Red` arm, ledger balanced |
| control `data_result_constructed_by_platform` | the same with `Tint` | the `Tint` arm, ledger balanced |
| `last_owned_parent_with_string_child_released` | a `Named` whose label is built at run time, passed as its last reference to a function that captures it and returns `n` | ledger balanced |
| `last_owned_parent_with_adt_child_released` | the same with `Boxed` | ledger balanced |
| control `parent_with_heap_child_dropped_in_program` | the `Named` program without the crossing | ledger balanced |
| control: none new | scalar fields across the boundary is the shapes cell, green | — |

Each cell reads the ledger the way the 1018 cells do. A red must fail on
its own clause: a crash cell asserts the exit signal or status, and reads
stderr for a build or load failure first. Defect lines, if red:
`class` from the vocabulary (`test` proposes; `qa` confirms), `locus=crates/cranelisp-platform/src/adt.rs`
for R1 and `locus=crates/cranelisp-platform/src/lib.rs::dec_rc` for R2,
`found=S127 owner=/dev`, both provisional.

- **If red:** carries on failing tests, listed at close. No action is
  filed. R1's repair touches the boundary's representation and R2's the
  release contract, so both go to `arch` before `dev`.
- **What the user should hear either way.** The S127 statement "host-side
  release of platform arguments, with the warm solve reading zero" was
  measured on strings and on ADTs with scalar fields. It says nothing
  about an ADT that owns a heap child. That is a limit of the evidence,
  not a fault in row HF-1.
- **Cost flag.** The fixture is a new workspace member. If the coordinator
  will not add one in Phase 6, both leads carry to S128 as one action to
  `qa`, with this table as its content.

**2. The sample harness and filesystem recipes.**

Opened `tests/scripts/user_samples.py` and the harness section of
`tests/AGENTS.md`. The harness already installs fixture files (`files`)
and already runs a REPL group against them. It has no way to run the
compiler with arguments. So the two recipes differ:

| Recipe | Today | In 6b |
|---|---|---|
| Dotted entry (`user/guide/modules.md`, "A dotted CLI entry") | The `a/b.cl` block is a `definition`: its lines are typed at a REPL in an empty directory. Nothing runs `--run a.b`; the exit of 7 is prose | A new sample kind runs the compiler with an argument list in the group's directory and compares exit status and exact output |
| Isolated `test-runner` (planned) | Expressible now: a `repl` group whose `files` create the backing file first, then `/mod` and `run-all` | Written as a `repl` group. The restart step stays `illustrative`, citing `tests/stdlib_conformance.rs::runner_from_an_isolated_root_module_leaves_the_entry_runnable` |

Yes, cover both in 6b. The harness exists so that a guide that stops
matching the compiler fails a check (user ruling, S123); an e2e cell with
its own fixture does not fail when the guide's text drifts.

Requirements on the new kind, for `test`:

- An argument list, not a shell string. No shell runs text from a document.
- `files`, the group directory as working directory, and the harness's
  existing environment isolation.
- Expected exit status in the metadata; the block body is the exact output.
- A detection proof in `tests/user_samples.rs` in the same change: a
  planted wrong exit status fails, a planted wrong output line fails, and
  the sound corpus passes.
- The contract paragraph in `tests/AGENTS.md` names the kind.

Order: `test` builds the kind and its proof first; `docs` then re-classifies
the dotted-entry block and writes the runner recipe against it. Grade when
done: measured, by the plants. Until then both recipes are asserted.

**3. The S126 constrained-helper handoff closes.**

The handoff was S126 plan §30.4: a file's constrained function used at
`Int` and at `Float` was refused in batch (T-NARROW, then red).

| Variable in `training`'s probe | Cell | Red first | Wave 6 log |
|---|---|---|---|
| One caller, two types, function in the same file | `tests/constrained_file_cluster_narrowing::s126_t_narrow_same_caller_int_and_float_{run,repl}`, with imported controls | S126 | pass |
| Two callers, one type each | `…::s125_t_narrow_file_int_use_preserves_float_{run,repl}`, with controls | S125 | pass |
| Constrained helper written below its users | `tests/spec_03_types::helper_after_users_constrained`, `…_repl` | S127 | pass |
| The published scheme keeps its constraint | `tests/repl_introspection::s126_file_loaded_sig_retains_inferred_constraint` | S126 | pass |

Grade: measured. `training`'s probe returning 8 agrees with the cells and
adds no variable they lack except a user trait in place of the prelude's
`Num`; lesson 33's extension (T127-4) will execute that program in the
examples harness. No new cell.

Owed, small:

- `test`: the five T-NARROW defect lines (four in
  `tests/constrained_file_cluster_narrowing.rs`, one in
  `tests/spec_05_definitions.rs`) lack `fixed=S127`, so a search for open
  defects still finds them. The comment above the `spec_05` cell still
  says one leg fails.
- `training`: the "QA handoff" paragraph in `examples/plan-examples.md`
  retires; its T127-6 already plans this.

**4. REPL §4.1.11 re-marked.**

The heading and three rows said the registration refusal was awaited. It
went green in wave 3. Each cited cell passes in the wave 6 log. Heading
and rows now read `Tested+Neg`; the negatives are the refused-pair cells
(the surviving candidate lists and the refused one is absent, at bare
lookup, `/sig`, `/info`, `/doc` and at a call) and the unconstrained use
still refused beside a clean lookup. The refused-pair cells were red
before wave 3, so the grade is measured.

Not done here: the partial rows of spec §8.3.10, §8.3.11, §8.6.1, §8.6.2
and §8.6.4 name cells that do not exist. Those are real gaps or stale
text; `qa` has not re-read them since §19.64.

### 19.66 Phase 6b: example references repointed; the three adopted REPL wordings

2026-12-10. `qa` ran nothing; cell states are from the wave 6 log.

**1. Renamed examples.** Seven references in four plans are repointed to
the new lesson numbers (S121 plan, S122 and S123 deltas, and three lines
of this plan). The plans are not in a collection the checker treats as
historical, and declaring one is not `qa`'s file, so repointing is the
supported route. Each reference names the same lesson under its new
number; a lesson's content may have changed since the plan's date.

**2. The three wordings (user ruling 1, "agreed").**

| Wording | Covered by | Verdict |
|---|---|---|
| Module-demo scenario 4: qualified access reaches a symbol only when language §8.6.6 and §8.7.3 make it accessible | REPL: `undeclared_child_not_accessible_neg_qualified_repl`, `private_product_accessor_not_reachable_from_outside_neg_repl`, `private_submodule_cold_import_not_allowed_neg_repl`. Other legs: `glob_import_private_not_accessible_via_qualified_ref_neg`, `private_submodule_cold_qualified_not_allowed_neg`, `private_submodule_ancestor_level_qualified_neg`. Seam: `checker::tests::test_resolve_qualified_private_denied` and its subtree twin | Covered. The scenario adds no rule; it defers to the language sections, whose cells these are. `qa` did not confirm that a plain private function has a REPL-driven leg; resolution has one path, so mode is not a variable |
| Scenario 6: bare `/mod` attempts the original entry; a retired entry follows §3.9 | `tests/s127_module_rules::retired_dotted_entry_bare_mod_reports_entry_unavailable`, `…_returns_after_restore`; `tests/repl_lifecycle.rs::mod_no_arg_returns_to_entry_module_not_user`, `…_default_entry_is_user` | Covered, Tested+Neg, already on §3.9's row |
| §18: after a refused shrinking re-entry, macros committed at earlier checkpoints stay | `tests/s127_module_rules::shrinking_reentry_diagnostic_names_the_macros_kept` and its control read the diagnostic. The effect is read only at the seam: `session_v4::persistence_tests::a_shrink_found_at_the_entry_end_keeps_its_checkpoints_and_publishes_nothing_else` | One clause short at the REPL |

Allocated to `test`, this sprint, small: in
`shrinking_reentry_diagnostic_names_the_macros_kept`, a fifth turn `(a)`
after the refusal reads 33 (the checkpointed redefinition is in effect),
and in the control a call of `f` still reads 11 (nothing was kept, so
nothing changed). Written after the behaviour, so asserted, not measured,
unless `test` shows it red against a build that discards the checkpoint.

### 19.67 Audit leads R1 and R2 reproduced: attribution

2026-12-10. Read from `test`'s transcript (`/tmp/test-s127-platform-results.txt`),
the nine cells of `tests/s127_platform_adt_boundary.rs` and the fixture
`platforms/adt-probe/src/lib.rs`. `qa` ran nothing. Both leads of §19.65
are defects. Neither falsifier was observed.

| | R1: nullary variant across the boundary | R2: release of a parent holding heap values |
|---|---|---|
| Reds | `nullary_argument_tag_read`, `nullary_argument_released_by_capture`: "dispatch failed: segmentation fault", exit 1. `nullary_result_constructed_by_platform`: signal 4, no output | `last_owned_parent_with_string_child_released`: 5 allocated, 4 freed. `last_owned_parent_with_adt_child_released`: 6 allocated, 4 freed |
| Controls | The three data-variant twins pass. Each differs from its red only in the variant's field count | The same parent dropped in the program balances at 5 and 5. A scalar-field variant released by capture balances at 2 and 2 |
| Fails on its clause | Yes: the fixture builds and loads, the controls run on it, and the failure is at dispatch | Yes: results are right; only the ledger clause fails |
| Mechanism | Arguments: confirmed. The program passes the tag as an integer (spec §12.1.4) and the wrapper dereferences it. Result: symptom confirmed, mechanism asserted. The wrapper returns a heap block where the program expects a tag; *refuted if* the emitted match on the result reads a header | Confirmed. The loss equals the number of blocks the parent refers to: one for a string, two for a `Named` and its string. A drop that visited fields would lose none |
| Class | `scalar-as-pointer` | `rc-miscount` |
| Where it lives | `crates/cranelisp-platform/src/adt.rs` (`read_tag`, `construct`) and the inherited count operations. The backend conforms to the spec | `crates/cranelisp-platform/src/lib.rs::dec_rc`. The host's `free` conforms to its row |
| Owning surface | The boundary contract. No document says which side adapts a nullary value | The boundary contract. No document says who releases what a block refers to |
| Owner on the line | `owner=/arch`, until `arch` names the side; then `/dev` | `owner=/arch`, likewise |
| Age | Older than S127 | Older than S127; row HF-1 neither caused nor promised it |
| Grade of the finding | Measured: red cells with discriminating controls | Measured, likewise |
| Shipped exposure | None found: the only shipped platforms using the ADT wrapper are `shapes` and its bad-ABI twin, both one product with integer fields | The same |

For `test`: add `owner=/arch` to the five defect lines. The classes and
loci stand.

**What `arch` receives.**

- R1. Decide which side adapts. Either the wrapper recognises an
  immediate tag (it then needs the rule that tells a tag from a pointer,
  and `construct` with no fields returns the tag), or the host converts at
  the crossing. The first changes what the wrapper type means and is a
  public-API question for the platform crate; the second is a backend
  cost on every sum-typed crossing. Evidence: three reds, three controls.
- R2. Decide who releases a block's referents: the platform by walking
  its embedded schema, the host through a new callback that runs the
  type's drop code, or the author by a documented obligation. The first
  depends on R1 (a nullary child must not be dereferenced); the second is
  an ABI addition. Evidence: two reds, two controls.
- Both. Whether the platform ABI version moves.

**For the user.**

- A platform function that takes or returns a sum type crashes on any
  variant with no fields. The host reports the fault and exits 1 for an
  argument; a returned value stops the process with no message.
- A platform function given the last reference to a value that holds
  strings or other heap values frees the outer block and leaks the rest.
- Both are older than S127 and reach no shipped platform. Five failing
  tests carry them. S127 does not repair them unless the user says so;
  `arch` decides the contract first.
- The S127 statement about release of platform arguments stands for
  strings and scalar-field values, and for nothing wider.
- `user/guide/writing-platforms.md` tells authors their signatures use
  ordinary types and states neither limit. That is `docs`' to say until
  the repair.

### 19.68 Defect intake: a default method calls another impl's sibling

2026-12-11. From `dev`(stdlib), building the `Eq` and `Ord` defaults.
`test`'s cells are `tests/default_method_impl_order.rs`. `qa` ran the
current binary and the base binary (commit `66561a42`) directly on
fourteen probe programs, `--run --no-cache`, and two REPL sessions; no
suite run. Probes are in the session scratchpad under `dord/`.

**The fault is wider than the report.** The reported form fails to
compile. A second form compiles and returns the wrong answer.

Every probe uses the trait of `test`'s fixture: `eq2` required, `ne2` a
default that calls `eq2`. "Inherits" means the impl does not write `ne2`.

| # | Impls, in file order | Call | Requires | Current | Base |
|---|---|---|---|---|---|
| 1 | `Bool`, then `(Pair a b)` | `ne2` at `Bool` | 7 | refused at codegen: `Bool`'s default calls `Pair`'s `eq2` | refused, same callee |
| 2 | `(Pair a b)`, then `Bool` | `ne2` at `Bool`; at `Pair` | 7; 9 | 7; 9 | 7 |
| 3 | `Bool` (`eq2` is `true`), then `Int` (`eq2` is `false`) | `ne2` at `Bool` | 9 | **7** | **7** |
| 4 | `Int` (`false`), then `Bool` (`true`) | `ne2` at `Int`; at `Bool` | 7; 9 | **9**; 9 | **9**; 9 |
| 5 | `Bool`, then `(Pair a b)` writing its own `ne2` | `ne2` at `Bool` | 7 | 7 | not run |
| 6 | `Bool` in the trait's file; a parametric `Box` impl in another module | both | 7; 3 | both right | not run |
| 7 | Probe 3, each form its own REPL turn | both | `false`; `true` | both right | not run |
| 8 | Two parametric impls, either order | both | each its own | all right | not run |

- **Mechanism.** Each inheriting impl receives a copy of the default
  body, and the copies keep the template's source spans
  (`generate_default_methods` in
  `crates/cranelisp-typecheck/src/traits/impl_check.rs`). The checker
  records each call's resolved callee by span, per cluster. Two copies in
  one cluster share one record, and the earlier concrete copy ends with
  the later copy's callee.
- **Discriminating controls.** Probe 5 removes the second copy and the
  fault goes. Probes 6 and 7 keep both copies and put them in different
  clusters, and the fault goes. Probe 2 and 8 show a parametric copy is
  never the victim. Not read: why. *Refuted if* a fix that gives each
  copy its own record leaves probe 1 or 3 red.
- **Owning surface:** `cranelisp-typecheck`. The backend compiles the
  callee it is given; in probe 3 it has no way to know.
- **Class:** `node-span-collision`, classed at the node producer.
  Line: `class=node-span-collision locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::generate_default_methods found=S127 owner=/dev`.
- **Age:** older than S127. Probes 1, 3 and 4 behave the same on the base.
- **Hazard not probed:** the same span-keyed tables hold expression
  types. A default whose body's types differ by impl may be affected
  with no call in it.

**Cells for `test`**, in `tests/default_method_impl_order.rs`, three
modes each, file-loaded at the REPL as the existing cells are:

| Cell | Probe | Requires |
|---|---|---|
| `bool_default_calls_its_sibling_after_parametric_impl` (exists) | 1 | 7 |
| control `…_with_parametric_impl_first_control` (exists) | 2 | 7 |
| `earlier_concrete_default_calls_its_own_sibling_not_the_later_impls` | 3, and 4 at `Int` | 9, and 7. The two `eq2` bodies are the constants `true` and `false`, so a wrong callee changes the answer; `eq-bool` and `eq-i64` agree on these arguments and hide it |
| `later_concrete_default_calls_its_own_sibling` | 3 at `Int`, 4 at `Bool` | right today; guards a fix that moves the fault to the other copy |
| control `second_impl_writing_the_method_leaves_one_copy_control` | 5 | 7 |
| control `second_impl_in_another_module_control` | 6 | both right |
| `default_local_type_differs_by_impl` | a default with `(let [y a] (eq2 y b))`, at two concrete impls of different representation (`Int`, `String`) | each right. Reported red or green; `qa` attributes |

For `dev`(typecheck), with the fix: a module test at the seam that two
copies of one template in one cluster keep distinct callee records, red
first. After the fix `dev`(stdlib) re-applies the saved `Eq` and `Ord`
patch; the stdlib conformance cells and the full run are the acceptance.

**For the user.** Before S127 and now: when two types in one file both
inherit a trait's default method, the first type's default can call the
second type's method. It either fails to compile or returns a wrong
answer silently. No shipped library had a default method, so nothing
shipped is affected; the `Eq` and `Ord` defaults would have been the
first. It is on the sprint's focus crate and is fixed this sprint.

### 19.69 The default-method cells accepted; the abort attributed; the type record's collision shown apart

2026-12-11. Read `test`'s transcript (`/tmp/test-s127-default-method-results.txt`).
`qa` ran six more probes on the current binary, `--run --no-cache`, with
the allocation ledger on; no suite run.

**1. Accepted.** Seven cells, three red, four green, three modes each.

| Cell | State | Fails on its clause |
|---|---|---|
| `bool_default_calls_its_sibling_after_parametric_impl` | red | yes: the codegen refusal names `Bool`'s default and `Pair`'s `eq2` |
| `earlier_concrete_default_calls_its_own_sibling_not_the_later_impls` | red | yes: both orders give the later impl's constant |
| `default_local_type_differs_by_impl` | red at `Int`, green at `String` | yes: see 2 |
| the parametric-first, later-copy, own-method and other-module cells | green | — |

**2. The `Int` abort is the callee record, not the type record.** The
panic is in `crates/cranelisp-intrinsics/src/heap_string.rs` at address
0x21, which is 17 + 16: `str-eq` reading the integer 17 as a string. The
`Int` copy called `String`'s `eq2`. It is the fault of §19.68 with a
crash for a symptom. Same class and locus; `qa` wrote the defect line and
a two-line note on the cell at the coordinator's direction.

**3. The type record collides too, and no cell isolates it.** With both
`eq2` bodies the constant `true`, a wrong callee cannot change anything:

| Probe | Impls, in order | Call | Requires | Observed |
|---|---|---|---|---|
| ya | `Int`, then `String` | `ne2` at `Int` | 7 | signal 7 (bus error) |
| yd | `Int` only | the same | 7 | 7 |
| yb | `String`, then `Int` | `ne2` at two built strings | 7, ledger balanced | 7; 7 allocated, 5 freed |
| yc | `String` only | the same | 7, balanced | 7; 7 and 7 |

The earlier copy's values take the later copy's representation: an
integer is counted as a heap value, and two strings are never released.
The single-impl controls separate it from the default body itself. One
mechanism, a second table. Mechanism for this table is inferred from the
controls, not read in source. *Refuted if* fresh spans per copy
(`design/typecheck/traits.md` §4.2) leave ya or yb failing.

**For `test`, two cells and their controls,** in the same file, three
modes: `earlier_copy_keeps_scalar_locals_with_constant_siblings` (ya;
control yd) and `earlier_copy_releases_heap_locals_with_constant_siblings`
(yb, reading the ledger; control yc). Same defect line. They reject a fix
that separates the callee record only. They may be written while
`dev`(typecheck) works; they must be red on the unfixed build to count as
measured.

**Acceptance of the fix:** the three reds and these two green; the green
cells still green; `dev`'s module test red first; then the stdlib patch
and a full run.

### 19.70 Phase 6b acceptance: the run on the final tree

2026-12-11. One full run by `qa`, holding the test lock.

**Provenance.**

| | |
|---|---|
| Source | `main` at `66561a42` plus the uncommitted S127 tree: 422 changed paths, 78 of them untracked; `git diff HEAD` SHA-256 `ea49b0ae…b0663a` (untracked files are outside that hash) |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f323c7ed…dc98b563` |
| Build | Incremental, not from `cargo clean`: `cargo nextest run --no-run` rebuilt `cranelisp-typecheck` and the binary in 24 s, then the run used those binaries |
| Toolchain | rustc 1.99.0-nightly (0e29c21d9), cargo-nextest 0.9.140, Linux aarch64, 14 cores |
| Logs | session scratchpad, `accept6b/full.log`, `fails.txt`, `provenance.txt`, `clippy.txt` |

**Numbers.** 9,826 run, 9,804 passed, 22 failed, 1 skipped, 486 s.
The Phase 5 run (§19.64) was 9,798 run, 19 failed, 448 s.

| Change against §19.64 | Cells |
|---|---|
| Red there, green here | 2: `facade_pif_rows::platform_repr_c_field_order_frozen`, `public_api_relocations::public_api_check_runs_against_every_baselined_crate`. `arch` regenerated the baselines at the wave 6 checkpoint |
| New and red | 5: the R1 and R2 cells of `tests/s127_platform_adt_boundary.rs` |
| Red in both | 17 |
| Green there, red here | none |

**Every red traced.**

| Reds | Record | Owner |
|---|---|---|
| 10, `tests/s127_impl_fixed.rs` | ACT-1134: specified, not built | `dev`(typecheck), a later sprint |
| 2, `module_capacity_diagnostic_is_located_at_the_exceeding_definition`, `…_repl` | defect line; ACT-1128 | `dev` |
| 2, `long_list_release_does_not_exhaust_the_stack_{run,link}` | defect line | `dev` |
| 2, `function_result_from_an_overloaded_call_is_typed_before_its_use`, `…_in_a_fixed_position` | defect line; older than S127 | `dev`(typecheck) |
| 1, `a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild` | defect line; ACT-1127 | `dev`(`src/`) |
| 3, nullary variant across the platform boundary | defect lines, `owner=/arch`; §19.67 | `arch`, then `dev` |
| 2, last-owned parent with a heap child | defect lines, `owner=/arch`; §19.67 | `arch`, then `dev` |

No regression: no red lacks a record.

**Adequacy against the settling target.**

| Target | Verdict | Evidence |
|---|---|---|
| No failing test attributed to `cranelisp-typecheck` | **Not met, by 12 tests, all carried knowingly** | The ten impl-fixed cells and the two plain-function overloaded-result cells are typecheck's. Neither is a regression; the first is unbuilt specification, the second older than S127. The crate's own 1,104 tests pass |
| No build warning on it | Met | `cargo check -p cranelisp-typecheck --tests`: 0 warnings |
| No open review finding on it | Met, by the dispatch log; `qa` did not re-read the reviews | |
| (`dev` gate, not the target) no new clippy lint | **Not met** | 177 lib lints now, 160 at `66561a42`; 55 test-only now, 42 then. 23 of the 30 added are `result_large_err`, the lint that makes up most of the base count |
| One path for import and qualified reference | Met | condition 49 cells, §19.64 |
| ACT-1125 ruled; conditions 48 and 49 conform | Met | §19.64 |
| Defect 1018's cells pass | Met | the four `s124_print_balance_*` cells and the warm solve pass in this run |
| Every focus-band filing disposed | Met | §19.64 |
| No touched module left worse | Met on tests; the clippy row above is the exception | |

**Adequacy against the four 6b rulings.**

| Ruling | Verdict | Evidence, and its grade |
|---|---|---|
| 1. Three REPL wordings | Adequate | §19.66. Scenarios 4 and 6: cells red before their waves, measured. §18: the added turn passes; written after the behaviour, asserted |
| 2. `Eq` and `Ord` defaults | Adequate | The default-method fault it exposed: 6 cells red first and green here, 5 controls, measured (§19.68, §19.69). The defaults themselves: 40 stdlib conformance cells and the stdlib self-tests pass; `review` reports the self-tests discriminate. Behaviour-preserving change, so asserted by an unchanged suite, not red-first |
| 3. Reproduce R1 and R2 | Adequate | 5 reds with 4 discriminating controls, measured (§19.67). The limits are stated in the platform guide |
| 4. Expressions guide and sequence redesign | Adequate | The guide is in the sample harness, 25 harness cells pass; the new sample kind has planted-fault proofs for exit and output (`sample_argv_detects_wrong_exit_and_output_then_clears`), measured; both recipes use it. The lesson replay is `test`'s report (41 of 41 in four configurations); `qa` read the nine `tests/examples.rs` cells green and did not repeat the replay |

**Residuals and carries.**

- Carried on failing tests: the 22 above.
- Carried on actions with no test: ACT-1132 (four ungated scheduler
  records, two `src/` residuals); ACT-1133 (advisory); ACT-1124 (the
  clean-up step).
- Owed, small, before the commit: `fixed=S127` on the five defect lines
  of `tests/default_method_impl_order.rs` (`test`). All eleven cells pass.
- The clippy rise on `cranelisp-typecheck`: `dev`(typecheck) to remove or
  the coordinator to record as accepted.
- Suite time: 486 s against the documented 265 s and the eight-minute
  ceiling. `stdlib_all_public_modules_compile_and_run` is 242 s (223 s
  in §19.64); eight sample-harness cells exceed 60 s. The root guidance's
  figure is stale. For `sprint`.
- Not re-read by `qa`: the five partial rows of the modules chapter
  that the Phase 6a intake entry of this plan lists; `design`(int)'s
  shard answer.
- The R1 and R2 contract brief by `arch` is marked not approved.

**Asserted, not measured** (cells written after the behaviour, or
evidence by an unchanged suite):

- From Phase 5, as §19.64: the runner-pattern cells; the generic-impl
  refusal cells; the restart and quit observers; the e2e cells of §19.23
  to §19.26 and §19.32; the superseded-token assertion, debug builds only.
- From 6b: the §18 turn in `shrinking_reentry_diagnostic_names_the_macros_kept`;
  `later_concrete_default_calls_its_own_sibling` (green before and after,
  a guard); the `Eq` and `Ord` defaults' equivalence; the isolated
  `test-runner` recipe's restart step (illustrative, citing an e2e cell);
  the 41-lesson replay as far as `qa` is concerned (reported, not read).
- The type record's collision (§19.69) was red first on `test`'s two
  cells; its mechanism in source is inferred from controls.

### 19.71 Clean-up step: coverage annotations moved out of headings (ACT-1124)

2026-12-11. No cargo test was run.

- **Claim checked first.** 679 headings in 36 files under `spec/` and
  `repl/spec/` carried an annotation. The action's "roughly 1,200" counts
  table rows, which the user's request does not cover.
- **Moved.** Each annotation is now `<!-- coverage: [...] -->` on the line
  after its heading. Headings keep number and title only. No annotation
  text changed. Row annotations are where they were.
- **Same before and after:** the reconcile script's check output (1,672
  live citations, 0 dead, 0 cleared) and gap list, and the link check.
- **Detection in the new form.** A planted citation of a missing test and
  a missing file inside a moved annotation: the reconcile script reports
  both; the document checker reports the missing file when the citation
  carries its `.rs` path. Both are silent with the plant removed. The
  document checker never validated the short `tests/file::name` form; the
  reconcile script does.
- **Not the same:** the script's `stale` mode reads pending tags from
  heading lines: 194 proposals before, 0 after. `test`'s to repair.
- **ACT-1124 stays open**, rewritten to what remains: the root guidance
  and the spec directory's guidance still describe annotations on
  headings, and the `stale` mode.

### 19.72 ACT-1124 closed

2026-12-11. Verified in source, no cargo run: the root guidance and the
spec directory's guidance describe the comment-line form; no heading
carries an annotation; the reconcile script's `stale` mode lists the same
194 proposals as before the move (compared with line numbers removed).
`test`'s six regression tests and its scratch `apply-stale` are its
report; `qa` did not run them. The action file is deleted.

### 19.73 The run before the commits

2026-12-11. 9,826 run, 9,804 passed, 22 failed, 1 skipped, 503 s. The
failing set is the 22 of §19.70, name for name; nothing is newly red and
nothing newly green.

Source: `main` at `66561a42` plus the uncommitted tree, 456 changed paths,
`git diff HEAD` SHA-256 `0100c629…f3d58689`; `cargo nextest run
--no-fail-fast`, default profile, incremental build. Since §19.70 the tree
gained `dev`(typecheck)'s lint repairs, the reconcile script's change and
document edits. Logs: session scratchpad, `accept7/`. The run is 17 s
slower than §19.70 and past the eight-minute ceiling.
