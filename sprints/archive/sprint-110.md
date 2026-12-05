# Sprint 110: Backend pure keyed-lookup consumer — the resolution-boundary centrepiece

**Status**: CLOSED (user-approved 2026-07-16 — archived to `sprints/archive/sprint-110.md`)

**Goal**: Land the user-directed S110 **centrepiece (0583)** — make the backend a
**pure keyed-lookup consumer**: typecheck emits fully-qualified SYMBOLS *and*
fully-qualified TYPES on every mono-view reference, and the backend performs **zero**
name resolution and **zero** bare-type-name resolution. This collapses the recurring
"two resolvers, one name" mirror class at its architectural root (3× in S109 alone).
Plus the two S109-close items ruled into S110: the **stdlib-compile smoke gate (0605)**
and the **index-feed write-race isolation fix (0604)**.

**Audit**: `cranelisp-backend` + the resolution seam (CONFIRMED Phase 4, per `/arch` §7).
Rotation pulled forward because the S107 backend audit MISSED the resolution-boundary
violation (0583 finding). Read-only, dispatched in the Phase 6/7 window — **ideally
post-W3** so it assesses the end-state and its "bounded-context responsibility boundary"
lens verifies the grep-zero (`resolve_*` gone). → `audits/cranelisp-backend-s110.md`;
disposed S111 Phase 1.

## Phase 7 — Outcome (DRAFT 2026-07-16, awaiting user close approval)

**Baseline: 7 RED, every one a recorded carry** (no genuine regression). Full suite 4,590 passed / 7 failed / 1 skipped; CLIF + REPL goldens byte-identical throughout.

### Delivered

- **CENTREPIECE (0583) — backend is now a pure keyed-lookup consumer.** Typecheck emits FQ symbols + FQ types on every mono-view reference via span-keyed carriers (`resolved_target` / `resolved_ctor` / `impl_module`); the backend does ZERO name/type resolution. W3 deleted `resolve_driven` + `resolve_chain` + the `symbol_tables.iter()` global scan + ten `resolve_*` entry points + `lookup_constructor` (**−993 LOC**). `/audit` independently verified **grep-zero** (13 resolver names survive only as past-tense deletion comments; zero live defs/calls) and strong keyed-consumer coherence (every seam hard-fails loudly, no soft-fallback hybrids). Producer precision closed across all four axes (0616 key-values, 0620 carrier-value/`storage_fq()`, 0622 map-instance, 0619 self-recursion carve-out). New **Principle 24 "Resolve once"** embodies it (authored/consumed; ratification is this close's act — see Findings). Contracts folded into rustdoc + BC §2/§3 + interfaces.md; `backend-keyed-consumer.md` LANDED. R-2 ADT-entry builder wired both callers (typecheck + `bootstrap.rs`), collapsing the hand-built synth-ADT duplication.
- **Typecheck resolution chain converged.** 0590 (four TypeExpr resolvers → one `TypeExprCtx`), R16/R17 error-quality lift (§3.11 dispatch-outcome-grounded ambiguity messages — replaces opaque backend leaks), C-4 (multi-arity `main` mode-uniform exit), and the finalize.rs `AmbiguityScanPhase` duty-split (B1 wrong-reject + B2 wrong-accept both cured).
- **Direct vec-assoc UAF fixed** (W2, the direct `(vec-set v i x)`-return shape; behaviorally verified, mode-uniform). Sibling shapes carried (below).
- **src-audit hygiene drain (R-1/R-4/R-5/R-6), all behaviour-invariant:** repl god-file 5,237 LOC → 5 cohesive files (worst 1,645, ratified); six over-budget functions decomposed + four param-cap context structs; S87 residue swept (dead accessors, `allow(dead_code)` population, `extra_jit_symbols` vestige, production unwrap→`unreachable!`) + the phantom shim deleted (`/qa`-ruled DEAD); repo/comment hygiene.
- **Spec:** §3.5.5 monomorphic-`let` polymorphism-boundary sidenote (normative + movable, hedge retired, capability parked — 0612).
- **Design currency:** `design/int/` (five-file repl map, `agent.md §2.2` form-count rule), `interfaces.md` carrier narrative, return-poly §5 ratified-as-(A), 0626 §25.5 severance ruled WON'T-DO (evidence-gated).
- **Phase-6 user-facing (scoped-to-deltas, user-ruled):** `/repl` — all deltas PASS, return-poly showcase added to `05-traits.demo`, regression green (13 demos + 27 archive guards). `/examples` — deltas confirmed mode-uniform, `36-multi-arity.cl` added (a learning-sequence gap the C-4 fix enabled) + its e2e row pinned. `/docs` — `user/` already consistent, no manufactured edits. `/audit` — end-state clean, 8 S111 recommendations. `/port`+`/stdlib` regression-only (green suite + goldens establish it).

### Deferred (with rationale)

- **vec-assoc COW siblings** (let-wrapped + match-arm × REPL/`--link` = the 4 RED guards) → S111: `/arch` ruled the 3-layer ownership root (`ResultMode::MayAliasOf` + truthful COW facts + prelude-fallback-aware envs, schema 19→20); one coordinated change-set with the committed sibling repros as the trigger (§3.7; matrix = 0623).
- **0621 callees-alias** → S111 (rides the vec-assoc schema-20 bump; evidence-gated — the session-transaction reverse index that would bite is not yet live).
- **0604 index-race** → S111 (`/qa` re-attribution — proven foreground, not the index feed).
- **0613 quasiquote-not-desugared** → S111 (**needs a user normative confirmation**: is quote/quasiquote legal wherever an expression is legal — the strong default — or macro-clause-only? `derive` is the only corpus consumer). 0614 (`/stdlib` derive), 0615 (`/testing` agent-lane) ride with it.
- **0590 R1/I2** (0349 3rd instance — pre-existing safe-direction wrong-reject) → S111.
- **New Phase-6 gap FIXMEs (S111 Phase-1 input):** 0628 (HKT-on-primitive bare-convar leaks codegen, `/design` tc), 0630 (spec §5.1.2 bare-`:Vec` example uncompilable, `/spec`), 0631 (return-poly `:Type` remedy → errors catalogue, `/docs`).

### Findings

- **Principle 24 "Resolve once" — RATIFIED at close, strengthened (user-approved 2026-07-16, `d3ba245b`).** Authored Phase 3, consumed by BC/interfaces/overview, verified by `/audit`'s grep-zero. At the ratification gate the user strengthened it (`/arch` confirmed from intent, `44feb7a3`): resolution is a keyed-lookup *chain*, not a search; the no-ambient-scan-for-identity invariant is **compiler-wide**, not backend-scoped; two carve-outs (enumeration complete-by-construction — a tie is an ambiguity error, never iteration-order-broken; `/search` = human-facing REPL discovery, never identity). Acid test: *does the answer depend on incidental order (hash/insertion/directory)? then it is a scan → defect.* **Enforcement consequence → S111:** a compiler-wide sweep classifying every unindexed iteration as enumeration (legit) or identity-scan (defect) is now a well-defined audit/verification task (the `/audit`-found 4 backend `symbol_tables.iter()` trace/utilization/JIT walks are legit enumerations under carve-out 1).
- **AUDIT CALIBRATION — process lapse:** `/audit` found the **backend-s107 assessment was never disposed** (its §4 trail empty), so four of its recommendations hit their 4th consecutive audit. **S111 Phase 1 MUST dispose BOTH `backend-s107` and `backend-s110`.** The typecheck-s108 and src-s109 assessments WERE disposed correctly — s107 is the sole lapse, on the protocol's inaugural application.
- **Escalation review:** zero model-tier escalations; the sprint's difficulty was absorbed by iteration + `/review` at default tier. `/review` caught every hard spot (W0 ×2 Blockers, 0620, narrow vec-assoc, 0622, B1/B2) — the review discipline, not model escalation, was the mechanism. The default allocation held; frontmatter-vs-§II.3 audit CLEAN (14/14).
- **Phase-6 coordination wrinkle (caught + fixed in-sprint):** `/examples` 6b added a file that broke the examples e2e guard (owns `examples/`, not `tests/`); I dispatched `/testing` to pin the row immediately rather than defer — the baseline never shipped RED. A standing note that user-proxy file-set additions need the paired `tests/` guard row in the same logical step.
- **Producer-completeness as a recurring class:** the centrepiece's four producer gaps (0616/0620/0622 + 0619) were all the SAME shape — a span-keyed carrier has three correctness axes (key-value, carrier-value, map-instance) + the local-shadow carve-out; `/arch`'s exhaustive §1.1.3 3×9 matrix closed it. The lesson: a new cross-crate carrier needs its axis×path matrix enumerated up front.

## Scope (user-approved 2026-07-15 — breadth: BROAD)

A **centrepiece-led, broad** sprint. The through-line is the resolution boundary:
one initiative (0583) dissolves an entire recurring defect class, and the class's
sibling instances (the ADT-registration mirror R-2; the value-position mint class
0585; the four-mirror type-var resolver 0590) fold under it as the same
"one operation, re-derived per site, must be single-sourced" theme. The two
non-negotiable S109-close carries (0604/0605) ride alongside as their own tracks. The
user chose **broad**: the src/-audit hygiene track (R-1/R-3/R-4/R-5/R-6 → FIXMEs
0606–0610) drains in-sprint while backend is the audit-rotation focus, and **all three
adjacent standing carries** (vec-assoc UAF, R16/R17, C-4) are pulled in. Per "no defer
for size; decompose into waves," Phase 4 splits this — scope is not shrunk.

### 1. CENTREPIECE — backend pure keyed-lookup consumer (0583) — LEAD
`/arch`-designed, **phased one reference-kind per wave**, each following the S109 `§10`
template (resolved-FQ on the mono node → keyed read → hard `CodegenError` on miss,
Principle 18, no fallback). Two axes:
- **Symbol axis** — delete `resolve_driven` + the arbitrary-order `symbol_tables.iter()`
  global scan and the ten `resolve_*` entry points in
  `crates/cranelisp-backend/src/compiler/resolution.rs`. Per-kind waves: call targets
  (`resolve_got_target`, highest-traffic — start here), constructors (patterns done in
  S109 §10), effect/extern targets, arity/callable/callee-summary, vec-query. Each wave
  records the already-computed FQ on the mono node; backend does `tables.get(fq).get()`.
- **Type axis** — audit the mono view + backend (`schema.rs` layout-hash, ADT
  tag/layout, drop-glue, `heap.rs`) for any bare-type-name resolution/keying; ensure
  every type reference carries `FQTypeName` from typecheck and the backend keys on it.

**Folds under the centrepiece** (same mirror class):
- **R-2 (S109 src audit)** — `bootstrap.rs::register_synth_adt` ↔ typecheck's
  `register_type_def_with_ctor_infos` near-line-for-line mirror (S109 had to hand-apply
  the canonical-key change to BOTH). One ADT-entry builder in `cranelisp-types`, two thin
  callers. `/arch`-owned (a types-crate interface question).
- **0585** — value-position monomorphisation must be uniform across ALL value positions
  (Apply arg / Let / if-branch / match-arm / vector element), not per-position
  whitelisted (3rd instance of the class). The S109 *instance* was fixed (0571.2); this
  is the **class** record — the structural guard/invariant so a 4th position can't
  reintroduce the leak. `/arch` structural design + `/qa` value-position × {mint,die}
  matrix.
- **0590** — the written-type-var resolver is FOUR mirrors (`traits/type_resolve.rs` ×3
  + `form.rs`), each minting on its own. Same "one resolver" theme; `/design` (typecheck)
  single-source refactor. **Independent of 0583's backend seam** (S109 corrected the
  "folds in" premise) — co-scheduled for thematic coherence, sized as its own wave.

### 2. Stdlib-compile smoke gate (0605) — PROCESS, must-have
The coverage gap that let 0604 ship invisibly: stdlib self-tests are not in
`cargo nextest`; a compiler regression that breaks stdlib importability has zero CI
signal. Tier-1 gate: an e2e family behind
`use_workspace_stdlib_for_stdlib_conformance_only()` that `--run`s a program importing
**every top-level stdlib module** (enumerated at test time, not hand-listed), asserting
clean compile + exit 0; the failing MODULE is named. `/qa` design (gate in
`tests/plan/s109-attribution-index-feed-race.md §6`) → `/testing` build. Same infra wave
candidate: the `agent_flag_errors_on_non_agent_build` build-interleave race (nextest
profile/ordering fix). Tier-2 (stdlib self-test execution) sized separately, not S110.

### 3. Index-feed write-race isolation (0604) — DEFECT, must-have (user-ruled S110)
The background stdlib file-index feed racily writes a phantom public
`bit-and → primitives/bit-and` into the live `prelude` table, spuriously poisoning
`num.bits.test`'s legitimate `super`-import (blocks 27 self-tests). Root: the indexer
typechecks candidate modules through the real import-installing path against the LIVE
`symbol_tables`, then "undoes the residue" (R13) — mutate-live-then-undo, concurrent with
compiles, is the defect surface. **Durable cure = isolation by construction** (indexer
typechecks into staging/discard substrate, never live), NOT per-interleaving patches
(S61→S93 heisenbug lineage). `/dev` (int) + `/design` (int) records the isolation
contract. **Verify behaviorally** — ≥25-iteration sweep of the deterministic recipe on
the real stdlib lands WITH the fix (false-green-from-perturbation risk is why S109
carried it). Distinct crate/seam from 0583 (int shared-state isolation vs backend BC
violation) — thematically adjacent, may wave together.

### 4. src/-audit hygiene track (R-1/R-3/R-4/R-5/R-6 → FIXMEs 0606–0610) — IN SCOPE (broad)
Drains the S109 `src/` audit debt while backend is the rotation focus. **src-touching
work is SERIAL** (worktree isolation broken); these overlap files (repl.rs, process_form)
so Phase 4 pins an order. R-2 is not here — it folds into the centrepiece (§1).
- **0606 (R-1)** — decompose the 5,103-line `repl.rs` god-file (`repl/{search,format,
  commands}.rs`); `/dev` src/ + `/design` int cut sign-off (0580 template), public-api
  zero-diff.
- **0607 (R-3)** — `design/int/` currency pass: `int.md` as-built rewrite, surgical
  `agent.md §2.2` fix (documents a RETIRED classifier with a now-wrong MUST-NOT warning),
  44-doc sprawl triage (0578 template); `/design` int.
- **0608 (R-4)** — over-budget function batch worst-first (`main.rs::run` 394L/9 params,
  etc.) + narrative relocation into `design/int/`; `/dev` src/.
- **0609 (R-5)** — S87 residue (dead-code allows, `extra_jit_symbols` vestige, production
  unwrap) + the phantom-shim reachability verdict; `/dev` src/ + `/qa`/`/design` typecheck.
- **0610 (R-6)** — hygiene: gitignore `agent_trace.txt` + stray `user.cl`; refresh stale
  `lib.rs` comments; `/dev` src/.

### 5. Adjacent standing carries — IN SCOPE (broad)
- **vec-assoc UAF ×2** (backend RC/heap soundness, nondeterministic garbage) —
  co-scheduled since 0583 opens the backend and the audit rotation lands there. Repro
  owed (`/testing`, stdlib-free); backend triage.
- **R16/R17** — return-type-poly ambiguity *error quality* (dispatch WORKS; only the
  unresolved-case message leaks `__expr`-no-GOT-slot instead of clean §3.11). **Coordinated
  typecheck+int** change-set (dispatch-selected-no-impl signal + `src/exe.rs::validate_main`
  entry-ambiguity). The S109-close fix-now decision is now YES (broad).
- **C-4** — multi-arity-call-from-`main` "no main" misdirect (int/overload batch,
  `lifecycle.rs::lookup_main_code_ptr`). Repro + attribution triage owed.

### Longer carries (NOT pulled in)
- **0528** ownership_reuse, **S107** deftype_ctor_trailing — long-known carries.
- **0553** ownership instantiation entry point — Phase-H theme, carry.
- **0463** network-poll example — Phase 6 candidate.
- **0050/0052** — display-protocol / learn-system — blocked/user-deferred; not 2×-forced.
- **0589** (frontend type-var routing — in-crate backstop landed, no live bug),
  **0595** (rigid-unify structural hardening) — W6 residuals; low-pri, ride 0590's wave
  if that lands.
- **0603** — RESOLVED S109 (no FIXME file; §3.3.4 parenthetical now consistent with
  §3.4 monomorphic-`let`, `03-types.md:222`).
- **0612 (`/spec`)** — polymorphism-boundary sidenote. **USER-RULED 2026-07-15:** the
  monomorphic-`let` / rank-1 boundary is a deliberate language-definition line (retire the
  §3.5:388 "current implementation" hedge); `/spec` authors a detailed "supported vs
  decisively-not-supported" sidenote framing it as a **movable** boundary, then the
  *capability* (let-generalisation) is **PARKED** until a real limiting scenario appears.
  Doc-only, no compiler change, behaviour already GREEN-pinned. Dispatched S110; FIXME
  closes on sidenote landing.

### Out of scope (deferred, with rationale)
- **0577 threads C/D** (primer→99%, gap loop) — deferred WITH scenario testing; mine the
  observability signal (landed S109) first. Target: after scenarios seeded.
- **Phase H proper** (R3 machinery sprint → increments I/II → `--release`) — the
  centrepiece is a **Phase-H enabler** (backend-consumes-FQ is exactly the ownership
  codegen seam), but the ownership machinery sprint is the *next* Phase-H step, sequenced
  after 0583 cleans the boundary. Not opened this sprint.

## FIXME debt

| FIXME | Target skill | Status | Notes |
|---|---|---|---|
| 0583 | /arch | open | **CENTREPIECE** — backend pure keyed-lookup consumer (FQ symbols + FQ types) |
| 0585 | /arch | open | value-position uniform mint — class record + structural guard (folds under 0583) |
| 0590 | /design (typecheck) | open | four-mirror written-type-var resolver convergence (co-scheduled) |
| 0604 | /dev (int) + /design (int) | open | index-feed write-race — **attribution CORRECTED P3**: mutate-live seam S91-cured; real channel = shared-cache §25.5 write. `/dev` targets cache channel + trace-sweep-locates-first |
| 0605 | /testing (+/qa design) | open | stdlib-compile smoke gate |
| 0611 | /arch | open | R16/R17 unresolved-dispatch carrier — `/design` typecheck recommends transient `CheckResult.unresolved_dispatch` field (no types edit); `/arch` ratifies shape (filed P3) |
| 0606 | /dev (src/) + /design (int) | open | R-1 — decompose repl.rs god-file (5,103 lines) |
| 0607 | /design (int) | open | R-3 — design/int/ currency pass (int.md, agent.md §2.2, doc sprawl) |
| 0608 | /dev (src/) | open | R-4 — over-budget function batch worst-first + narrative relocation |
| 0609 | /dev (src/) + /qa/design (typecheck) | open | R-5 — S87 residue batch + phantom-shim reachability verdict |
| 0610 | /dev (src/) | open | R-6 — gitignore agent_trace.txt/user.cl; refresh lib.rs comments | <!-- doc-check: literal reason="Untracked working path recorded as history" -->
| 0589 | /design (frontend) | open | qualified-lowercase annotation mint hole — backstop landed, no live bug (low-pri) |
| 0595 | /design (typecheck) | open | rigid-unify structural hardening (W6 residual, low-pri) |
| 0553 | /dev (typecheck) | carry | ownership instantiation entry point — Phase-H theme |
| 0463 | /examples | carry | network-poll example — Phase 6 candidate |
| 0050 | /repl (blocked) | carry | list/seq pretty-printer — blocked on display-protocol impl |
| 0052 | /docs | carry | learn-system REPL feature — user-deferred S107 |

*(New FIXMEs from the audit disposition filed in Phase 1 once accepted.)*

## Audit disposition (S109 → `audits/src-s109.md`) — ALL SIX ACCEPTED (2026-07-15)

Disposition trail written to `audits/src-s109.md §4`. Broad breadth chosen → the full
src/-audit debt drains in-sprint.

- **R-1 — decompose `repl.rs` god-file** → **ACCEPTED → FIXME 0606** (`/dev` src/ +
  `/design` int cut sign-off).
- **R-2 — bootstrap↔typecheck ADT-mirror** → **ACCEPTED → folds into 0583** (§1); no
  separate FIXME.
- **R-3 — `design/int/` currency pass** → **ACCEPTED → FIXME 0607** (`/design` int).
- **R-4 — over-budget function batch** → **ACCEPTED → FIXME 0608** (`/dev` src/).
- **R-5 — S87 residue batch + phantom-shim verdict** → **ACCEPTED → FIXME 0609** (`/dev`
  src/ + `/qa`/`/design` typecheck).
- **R-6 — repo/comment hygiene** → **ACCEPTED → FIXME 0610** (`/dev` src/).

**`/audit` calibration (0583 finding):** the resolution-boundary violation was missed by
every prior audit. The "bounded-context responsibility boundary" lens (added S109, surfaced
R-2) is now a standing category; confirm the S110 rotation pulls `cranelisp-backend` +
the resolution seam forward (Phase 4).

## Architecture review (Phase 2) — `/arch`, 2026-07-15

**VERDICT: SIGN-OFF (with pinned revisions).** The broad scope is coherent; the
centrepiece is tractable and correctly framed as plumbing-not-new-logic; no bucket
needs re-scoping. Four pinned revisions/clarifications (marked ▲ below) bind Phase 3+.
Evidence base: `resolution.rs` read in full; mono-view carriers
(`cranelisp-types/src/{mono_expr,check}.rs`) read; all 26 backend resolver call sites
enumerated; a full type-axis survey of the backend (finding T below); the R-2 mirror
pair read side-by-side (`src/bootstrap.rs:131–285` ≡ `typecheck/src/adt.rs:123–211`).

### 1. The 0583 finding that reshapes the phasing — two facts the FIXME didn't have

**(F1) The transport already half-exists.** `MonoExpr::Var`/`MonoExpr::Apply` already
carry `resolved_call: Option<Box<ResolvedCall>>` — but only for trait-method /
sig-dispatch / auto-curry / builtin legs, and `ResolvedCall` carries **mangled names
and bare Symbols, not FQ identities** (no module leg). Every PLAIN reference (user fn,
primitive, ctor, effect, extern) rides `resolved_call: None` and is re-resolved by the
backend. Separately, typecheck ALREADY records every statically-resolved user-fn
reference as `FQSymbol` at the `infer_var` chokepoint (`checker.rs::record_user_fn_ref`,
the S101 `Def.callees` feed) — the FQ is computed and in-hand at exactly the seam the
carrier needs; the initiative is genuinely a recording change, not new resolution logic.

**(F2 — finding T) The type axis is ALREADY CLOSED except for one kind.** Full backend
survey: every type-identity read (`heap.rs` classify/mixed-adt, drop glue in
`rc_emission.rs`/`vec_codegen.rs`, `schema.rs` layout-hash closure, `trace_codegen.rs`
descriptor baking, `context.rs::lookup_type_def`/`ctor_meta_at`/`constructor_metas`)
keys on an `FQTypeName` read off the node's `Type::ADT`/`ConcreteType::ADT` — direct
two-level keyed reads through the single-sourced `cranelisp-types` readers
(`type_ctor_names`, `value_layout`, `member_key`). **Zero bare type-name resolution
exists.** The only bare resolver on the type axis is `context.rs:146
lookup_constructor(name: &str)` — constructor **construction/reference** position
(ctor `Apply` at `apply.rs:757/781`, nullary/data ctor `Var` at `literals.rs:202/218`,
ctor-as-value at `fn_as_value.rs:532`, plus two narrow synthetic-body fallbacks in
`match_codegen.rs:263/600`) — reaching `resolve_driven`'s arbitrary-order
`symbol_tables.iter()` scan. Pattern position was cured in S109 §10.
▲ **Revision 1: the sprint-plan "type axis" bucket re-scopes** from
"audit + FQ-ize schema/tag/drop-glue/heap" (already FQ — nothing to do) to
"ctor construction/reference folds into the symbol-axis waves as one more kind."
This SHRINKS expected work; it is not a scope cut — the end-state is unchanged.

### 2. The 0583 design shape (pinned now; full working doc + approved diff in Phase 3)

**One carrier serves every reference kind.** New span-keyed sidecar
`MethodResolutions.resolved_targets: HashMap<Span, FQSymbol>` (mirror of
`pattern_ctors`) + two mono-view fields
`MonoExpr::Var.resolved_target: Option<FQSymbol>` and
`MonoExpr::Apply.resolved_target: Option<FQSymbol>` (`#[serde(default)]`), populated
via a **required** `MonoExpr::from_expr` parameter (the §10 unforgettable-parameter
template, Principle 18). Semantics per §10.1: the FQSymbol is **the storage identity
under which the referenced `Def` actually resolved** (canonical `Type.Ctor` for sum
ctors; mangled-variant key for sig-dispatch/mono instances; the bare key otherwise) —
"whichever key HIT", recorded at the ONE typecheck resolution chokepoint. For
dispatch legs this makes `resolved_target` the module-bearing FQ of the mangled entry,
leaving `ResolvedCall`'s shape untouched (preferred over widening `ResolvedCall` —
one carrier, one backend read; `ResolvedCall` stays supplementary metadata for the
inline-builtin intercepts).

**Backend end-state**: ONE keyed fetch — `entry_at(&FQSymbol)` (the `ctor_meta_at`
generalisation) — then kind-discrimination on the ONE fetched entry's `DefKind`
replaces all ten resolvers: got-slot via `callable_got_slot()`, platform/poll via the
`PlatformEffect` variant, extern via `PrimitiveExtern`, vec-query via
`PrimitiveBody::Inline`, arity via `param_names.len()`, summary via `mode_summary()`,
ctor tag/meta via the `Constructor` variant. Carrier-miss or entry-miss =
**hard `CodegenError`** (Principle 18) — ▲ **Revision 2 (the Principle-8 guard): NO
soft fallback, ever, not even "temporarily".** A kind either reads the carrier with
hard-miss or still runs the untouched legacy path — a keyed-read-else-`resolve_driven`
hybrid is the half-resolver Principle 8 forbids and is the review's per-wave REJECT
criterion. `resolve_driven` never gains a sometimes-keyed mode; it only loses callers.

### 3. The phased wave plan (each independently correct-and-shippable)

| Wave | Content | Deletes | Shippability |
|---|---|---|---|
| **W0 — producer** (ONE coordinated `/dev` deployment, S109-W1 style; types diff `/arch`-pre-approved) | `cranelisp-types` carriers (sidecar map + 2 mono fields + `from_expr` required param); typecheck population at the resolution chokepoint for ALL statically-resolved reference kinds (user fns, primitives, ctors incl. construction position, effects, externs, mangled variants); **`CACHE_SCHEMA_VERSION` 18→19** same change-set | nothing | Behaviour-invariant: carriers ride unread; suite stays green; one schema bump for the whole initiative |
| **W1 — call seam** (`apply.rs` dispatch funnel — highest traffic, leads per the FIXME) | Callee dispatch reads `resolved_target` → `entry_at` keyed read; kind arms off the entry; ctor-`Apply` (`data_constructor_info`) included (finding T) | apply-site reach of `resolve_got_target`, `resolve_platform_effect_target`, `resolve_poll_effect_target`, `resolve_extern_target`, `resolve_callee_summary`, `lookup_constructor@apply.rs` | Whole kinds flip atomically w/ hard-miss; value seam still on intact legacy path |
| **W2 — value seam** (`literals.rs`, `fn_as_value.rs`) | Var/value refs read carrier: fn-as-value gate, closure-wrapper arity, vec-query discrimination, summary, nullary-ctor tag, ctor-as-value. **The 0585 guard lands here** (see §5) | `resolve_is_callable_target`, `resolve_func_arity`, `resolve_vec_query_primitive`, remaining `resolve_callee_summary` + `lookup_constructor` reach | Same atomic-kind rule |
| **W3 — deletion + residue** | Resolve the ONE identified bypass (below); then delete `resolve_driven` + `resolve_chain` + the `symbol_tables.iter()` scan + all ten entry points + `lookup_constructor`; `resolution.rs` shrinks to the two naming primitives (`got_data_symbol_name`, `inner_fn_discriminator_for`) | the resolver seam itself | End-state; the structural invariant becomes greppable (zero `resolve_*` in backend) |

**The one identified riskiest residual (W3 design question, named now):** bodies built
OUTSIDE the sidecar-threaded `from_expr` path — `lib.rs::lenient_mono_from_expr` +
the synthetic/lenient fallbacks at `match_codegen.rs:263` — have no carriers. Phase-3
design must either thread carriers through those view builders or prove-and-pin (unit
test) that the kinds reaching them are same-module/self-contained and give them a
scoped, non-driven keyed helper. This is exactly the class of hole that would otherwise
re-open the scan through the back door; it gets its own design subsection.

**Per-wave verification obligation:** each consuming wave's brief enumerates its call
sites (the §1 inventory is the checklist) and shows carrier coverage for each; any
backend-*synthesized* name (not a mono-node reference) gets explicit treatment. Fallback
posture if a late wave proves unreachable in-sprint: the shipped state after any
completed wave is coherent (fewer kinds keyed, legacy intact for the rest) — but carry
requires evidence per the no-defer-for-size rule, not habit.

### 4. Public-API / cross-crate impact table (per bucket)

| Bucket | `cranelisp-types` / public API | Cache | Cross-crate reach |
|---|---|---|---|
| 0583 W0 | `MethodResolutions.resolved_targets` (+1 field), `MonoExpr::{Var,Apply}.resolved_target` (+2), `from_expr` signature (−1/+1); baseline regen + `interfaces.md` + BC §3/§7 in the same change-set | **18→19** (the only bump this sprint) | typecheck (producer), backend (consumer, all internal — resolvers are `pub(crate)`, zero backend baseline movement) |
| 0583 W1–W3 | none | none | backend-internal |
| R-2 builder | +`AdtCtorSpec` (descriptor: name, typed named fields, `internal`, docstring, pre-allocated `got_slot`) + `build_adt_entries(fqtn, type_params, type_var_ids, adt_docstring, ctors, visibility) -> Vec<(Symbol, ModuleEntry)>` — pure, product/sum split + schemes + `ConstrADT` synth body + canonical `member_key`+bare-alias edges + `TypeDef` computed ONCE; callers keep their own inserters (typecheck's §8.6.5-aware staging insert; bootstrap's plain insert) and slot allocation | none (entry shapes unchanged) | typecheck `adt.rs` + `src/bootstrap.rs` become thin callers (one coordinated `/dev` change-set) |
| 0585 | none (folds into W2) | none | — |
| 0590 | none expected (typecheck-internal convergence); escalation path to `/arch` stays open per its FIXME | none | typecheck only; **independent of the 0583 seam** (confirmed — different files: `traits/type_resolve.rs` + `form.rs` vs `program.rs`/mono population) |
| 0604 | none expected. Contingency: if the indexer's staging/discard substrate needs a types-level primitive beyond the existing staging-view vocabulary, FIXME `target: /arch` — do NOT hand-roll a second staging shape in int | none | int-internal |
| 0605 | none | none | tests/ only |
| 0606–0610 | ▲ **Revision 3 (gate restated):** the binary has NO `public-api.txt` (BC §6) — the "pure decomposition" claim for 0606/0608 is gated by (a) **zero movement on any library crate's baseline** (none should be touched) and (b) e2e byte-identity + unit tier green. Do not invent a binary baseline to satisfy the letter of the claim | none | src/ only |
| vec-assoc UAF | none until triaged (repro first) | — | backend |
| R16/R17 | ▲ **Revision 4 (contingency flagged):** the "dispatch selected NO impl" signal crossing typecheck→int may need a types-level carrier (error variant or `CheckResult` field). Shape comes to `/arch` in Phase 3 with `/design` (typecheck)'s proposal — budget it in the wave, don't discover it mid-implementation | none expected | typecheck + int coordinated |
| C-4 | none | — | int |

**Landing discipline**: no types change-set lands in Phase 2 (S109 precedent held —
review-only phase, working tree left clean for `/sprint`). Phase 3: `/arch` authors the
working design doc (`design/arch/backend-keyed-consumer.md`: carrier contract, wave
briefs, the W3 residual ruling, per-site inventory) with the pinned W0 + R-2 diffs;
W0 executes as ONE coordinated `/dev` deployment (the `from_expr` signature change +
schema bump force cross-crate atomicity — a types-only landing would strand the
same-change-set bump rule); the R-2 builder may land `/arch`-side (additive, no
consumers, no serde change) with callers wired by `/dev`. Baseline-diff discipline
(regen via `cargo public-api --omit blanket-impls,auto-derived-impls -p
cranelisp-types`, `interfaces.md`, BC §7) applies to both change-sets.

### 5. 0585 — the structural-guard decision

**Ruled: the invariant is adopted; NO new machinery beyond what 0583 already builds.**
Three legs, two already in flight:
1. **One enumeration** — mint and die share the `for_each_child_expr` value-position
   walk (landed S109 0571.2; `/review` verifies the whitelist is actually deleted in
   the wave that touches it).
2. **The loud backstop is W2's keyed read** — under the carrier, a value-position `Var`
   whose target entry is a slot-less `Polymorphic` template hard-fails with a precise
   `CodegenError` ("generic value reference reached codegen without a mono instance"),
   in RELEASE builds too — strictly stronger than the FIXME's debug-assert candidate,
   and it replaces the misleading `undefined variable` leak (`literals.rs:191`). A
   4th value position cannot reintroduce a *silent* leak: it either flows through the
   shared walk (minted) or dies loudly at the keyed read.
3. `/qa`'s value-position × {mint, die} matrix proceeds as planned (unchanged).
The invariant's permanent manifestation: Principle 24 (§6) + a BC §2 (typecheck) note,
Phase 3. FIXME 0585 closes when W2 + the matrix land.

### 6. Recurring-mirror-class principle — decision

**NEW Principle 24 will be authored** (not an amendment — P7 states single-source but
does not bind the *stage* question; P17 is scoped to typecheck locality). Working
statement: **"Resolve once — a semantic identity (name, type, member, dispatch target)
is derived at exactly ONE pipeline stage and crosses stage boundaries as a resolved,
fully-qualified value; downstream stages perform keyed reads and hard-fail on a miss,
never re-derive."** Instances unified: 0583 (backend re-resolving names + the ctor
axis), 0590 (four typecheck resolver mirrors), 0585 (per-position re-derived mint
enumeration), R-2 (twice-derived ADT entry construction), and retrospectively the S109
§10/DC-11 class. Timing per the P21/P23 precedent and the close-only register rule:
**authored in Phase 3** (so the triad imports it during the waves — the import-block
trio update per `principles/CLAUDE.md` rides the same commit), **ratified at Phase 7
close**. The operative BC commitment ("the backend is a pure keyed-lookup consumer;
zero name resolution, zero bare-type-name resolution") is edited into BC §3 in Phase 3
regardless — BC statements are not register changes. This also discharges the
backend-CLAUDE.md contradiction the FIXME names (its "no trait knowledge, one dispatch
path" aspiration vs the live resolver).

### 7. Audit rotation — CONFIRMED

S110 pulls **`cranelisp-backend` + the resolution seam** forward, with the
"bounded-context responsibility boundary" lens as a standing category. Timing
recommendation to `/sprint`: schedule the audit AFTER the W3 deletion wave if the
schedule allows — the audit then assesses the end-state and its boundary lens verifies
the violation is structurally gone (grep-zero `resolve_*`), rather than auditing a
mid-migration tree. If waves slip, audit the as-is state and say so.

### 8. Coherence of the broad scope — confirmed, with ordering constraints for Phase 4

The through-line holds: §1–§3 buckets are genuinely one class (now nameable as
Principle-24 instances); 0604/0605 are correctly NOT conflated with 0583 (distinct
crate/seam — 0604's own FIXME records the non-fold; concur). Serial source-touching
constraints for Phase 4 to pin:
- **typecheck chain (serial)**: 0583-W0 first (it changes `from_expr` callers +
  `program.rs`), then 0590 (different files, same crate), then R16/R17's typecheck half.
- **backend chain (serial)**: W1 → W2 → W3; vec-assoc UAF triage/fix after its repro
  exists — schedule against the wave that has `apply.rs`/`heap.rs` open, don't
  interleave.
- **src/ chain (serial)**: 0604 early (must-have defect, `index_worker.rs`/`imports.rs`);
  **0606 before 0608** (the repl.rs decomposition changes the file map 0608's
  worst-first batch would otherwise churn against); R-2 caller wiring (`bootstrap.rs`)
  and C-4 (`lifecycle.rs`) slot anywhere in the chain; 0609/0610 small, late. 0607 is
  docs-only (`/design` int) and may run parallel to non-int work.
- 0605 (`/testing`, tests/ only) is low-collision; still serialize with any other
  tests/-touching work.
- Read-only/design-only work (0607, the 0609 phantom-shim verdict analysis, `/qa`
  matrices) may fan out in parallel per the standing rule.

**Sizing note**: this is a large sprint by wave count, per the user's broad ruling —
the decomposition above is what makes it executable; nothing is flagged unreachable
at review time.

### Next skills (Phase 3)

1. **`/arch`** (continuation): author `design/arch/backend-keyed-consumer.md` (carrier
   contract + pinned W0/R-2 diffs + W3 residual ruling + per-site inventory) + Principle
   24 (+ four import blocks) + BC §3/§2 edits + `interfaces.md`; land the R-2 builder.
2. **`/design` (typecheck)**: 0590 convergence note (its own wave, independent of the
   0583 seam) + the R16/R17 dispatch-signal proposal (escalate carrier shape to `/arch`).
3. **`/design` (int)**: 0604 isolation contract; 0607 currency pass; 0606 cut sign-off.
4. **`/qa`**: 0585 value-position matrix rows + the 0583 per-wave acceptance rows
   (kind-flip negatives: hard-miss pins per wave, mirroring §10.9's loud-miss pin) +
   0605 gate design confirmation.
5. Then `/sprint` Phase 4 wave/order pinning per §8.

## Skill plans (Phase 3)

### /design (typecheck)

**Task.** Two design deliverables authored (design-doc only; no source touched):

1. **FIXME 0590 — four-mirror `TypeExpr` resolver convergence.**
   `design/typecheck/type-expr-resolver-convergence.md`. The four parallel
   resolvers (`resolve::resolve_type_expr` + `traits/type_resolve.rs`'s
   `resolve_trait_type_expr` / `resolve_type_expr_hkt` / `resolve_type_expr_hkt_impl`
   + `form.rs::check_type_expr`) collapse onto the ONE `resolve::resolve_type_expr`
   behind a head-resolution `TypeExprCtx` (`self_type: Option<Type>` + a `ConVars`
   enum carrying HKT constructor-variable interception). Structural recursion +
   mint-on-miss + co-reference `var_map` single-sourced; the three free-function
   mirrors DELETED; the never-error `Named` fabrication arms ruled OUT (route
   through `resolve_terminal`). Staged: (A) mechanical `form.rs` collapse (drop
   `collect_type_var_ids`), (B) the `TypeExprCtx` convergence, (C) the rustdoc
   correction (trait sigs mint, they do not route `None`). **Standalone typecheck
   wave** (its own Phase-5 `/dev` deployment), independent of the 0583 backend
   seam. **No `cranelisp-types` touch / no cache bump / typecheck-internal
   `public-api.txt`** (`mod resolve` is private, zero baseline hits) — the `/arch`
   escalation path stays open but is NOT triggered.

2. **R16/R17 — the unresolved-return-poly-dispatch signal.**
   `design/typecheck/return-poly-dispatch-signal.md`. Signal = a return-poly
   dispatch UNRESOLVED after final substitution, grounded in the dispatch OUTCOME
   ("no impl selected"), NOT surface-type concreteness (which false-positived on
   `(add2 3 4)` in the S109 revert — the load-bearing negative). typecheck rejects
   ordinary body value positions directly at finalize with the shared §3.11
   message; the entry/eval RESULT position (`main` for `--run`/`--link`; `__expr`
   for REPL eval) typecheck cannot reject (Principle 19 — no entry designation),
   so the signal crosses to int. **Cross-crate carrier escalated to `/arch`
   (FIXME 0611)** with the recommended shape: a transient
   `CheckResult.unresolved_dispatch: Vec<UnresolvedDispatchSite>` field
   (typecheck-owned, int-consumed, NO `cranelisp-types` edit, NO cache bump — the
   set is empty for every valid program). Coordinated typecheck+int change-set;
   int half is `/design`+`/dev` (int).

**Refs.** `design/typecheck/type-expr-resolver-convergence.md`;
`design/typecheck/return-poly-dispatch-signal.md`;
`design/arch/fixmes/0611-r16-r17-unresolved-dispatch-carrier.md`;
`design/arch/fixmes/0590-resolver-mirror-family-convergence-onto-mint-capability.md`;
sources cited: `crates/cranelisp-typecheck/src/resolve.rs`,
`crates/cranelisp-typecheck/src/traits/type_resolve.rs`,
`crates/cranelisp-typecheck/src/form.rs`,
`crates/cranelisp-typecheck/src/traits/dispatch.rs`,
`crates/cranelisp-typecheck/src/program/finalize.rs`,
`crates/cranelisp-typecheck/src/result.rs`.

**Acceptance.** 0590: post-convergence there is exactly ONE `TypeExpr→Type`
minting walk (`/review` grep-criterion: zero `fresh_var`/`fresh_var_id` outside
`resolve_type_expr`'s `mint_free_var` closures; three deleted free functions);
the FV-13/FV-14 over-broadening guards stay green; the Named-tightening `/qa`
matrix (bare / qualified / unknown × {trait-sig, HKT-sig, HKT-impl}) is authored.
R16/R17: rows 16/17 flip from the `__expr`-no-GOT-slot leak to the clean §3.11
message; rows 13–15 stay green; `(add2 3 4)` (and every arg-directed dispatch)
stays computable and unflagged (the S109-revert fence); `/arch` ratifies the
FIXME-0611 carrier before the Phase-5 wave. Both are design-only this phase —
Phase-5 `/dev` (typecheck) + `/dev`/`/design` (int) implement.

### /design (int)

**Task.** Three design-doc deliverables authored (no source touched); all in `design/int/`.

1. **FIXME 0604 — index-feed write-race isolation contract.**
   `design/int/index-worker-isolation.md` (new; subordinate to `int.md` +
   the `heisenbug-race-closure.md`→`signature-body-prepass.md` isolation lineage).
   Records the **isolation-by-construction** cure: the background stdlib indexer's
   only output is the in-memory `importable_indices` rows; every intermediate
   (symbol tables / aliases / prelude-fallback / staging) is a function-local
   **discard substrate**, and the feed writes **no foreground-consumable cache
   artifact**. R13 becomes true by construction, not by cleanup. **Key finding:**
   the S91 refactor (`9ba2ca91`) already isolated the *in-memory* tables
   (`checked_typecheck_module` → `private_tables`), so the FIXME/attribution's named
   seam (mutate-live-then-undo in `index_branch_c`) is already cured — yet the defect
   still reproduces, because the feed still writes the **shared cache**
   (`shared.cache.record_source_hash`/`record_compiled` + a `.meta`) that a later
   real `/import` consumes as a cache-hit (§25.5). §3.3 severs that persistent-artifact
   channel; §3.1 flags the still-stale `index_branch_c` docstrings (retired
   mutate-live model) for `/dev` rewrite; §3.2 tightens the live `&shared.prelude_fallback`
   thread to a private snapshot. **Reviewer-greppable invariant** in §5 (zero
   `&shared.*` map into any install/typecheck/register call; zero `shared.cache`
   write on any index branch). **Contingency (Phase-2 Rev on 0604) evaluated and does
   NOT fire** — the substrate needs no new types-level staging primitive (a cloned
   `PreludeFallback` DashMap; the existing `SymbolTableAccess::cluster` view), so **no
   `/arch` FIXME filed**. Verify-first: `/dev`+`/testing` run the ≥25× trace sweep to
   LOCATE the residual writer (prime suspect = the cache channel) BEFORE patching
   (verify-fix-not-symptom).

2. **FIXME 0607 — `design/int/` currency pass.** (a) `int.md §3` rewritten to
   as-built (S81→S110 restructures: Wave-D landed → `eval.rs`/`repl.rs` split out;
   `session_v4/`+`process_form/`+`worker/` submodule dirs; `redefine.rs` transaction;
   phantom `scheduler_trace/` rename retired; per-file LOC no longer pinned — a
   subsystem+module-home map instead). (b) **Surgical `agent.md §2.2` fix**: the
   retired symbol-resolution classifier + its now-wrong "MUST NOT" warning replaced
   with the as-built **form-count rule** (`forms.len()==1 → Repl` else `Agent`,
   `symbol_is_known` NOT consulted; user ruling 2026-07-12, `src/agent/mod.rs:70-148`),
   the MUST-NOT now protecting the LIVE invariant. (c) HISTORICAL banners on 18
   superseded slice/working docs; a **doc-index** added to `design/int/CLAUDE.md`
   (0578 template: master / durable subsystem / active subordinate / reference
   lineage / historical). The full `agent.md` restructure stays deferred.

3. **FIXME 0606 — `repl.rs` decomposition cut sign-off.**
   `design/int/repl-decomposition.md` (new; the 0580 `program.rs` template — cut
   signed off first, mechanical move by `/dev` in Phase 5). The 5,234-line god-file
   cuts to `repl/search.rs` (the `/search` UI) + `repl/format.rs` (the `_doc`
   formatters) + `repl/commands.rs` (the `handle_*` battery, incl. `handle_imports`)
   + residual `repl.rs` (dispatch + prompt/banner/editor + the shared
   resolution/referer toolbox). Precise function→file boundaries with current line
   ranges, the shared-toolbox placement (§1.5), the `fq_arg_tests` three-way test
   split (§2), the FORMAT layout-render pressure valve (§1.6), and the
   behaviour-invariant / zero-library-baseline-diff acceptance contract (§4). Couples
   with deliverable 2 (`int.md §3.3` + `src/CLAUDE.md` module map update with the move).

**Refs.** `design/int/index-worker-isolation.md`; `design/int/repl-decomposition.md`;
`design/int/int.md §3`; `design/int/agent.md §2.2`; `design/int/CLAUDE.md`;
`design/arch/fixmes/{0604,0606,0607}-*.md`;
`tests/plan/s109-attribution-index-feed-race.md`; sources cited:
`src/session_v4/index_worker.rs`, `src/imports.rs`, `src/agent/mod.rs`, `src/repl.rs`,
`src/CLAUDE.md` §"Session/REPL module map".

**Acceptance.** 0604: the §5 grep is the `/dev`/`/review` structural criterion; the
≥25× real-stdlib sweep + write-seam unit test land WITH the fix (fail-on-revert);
twin guards stay green. 0607: `int.md §3` matches the tree (spot-check `session_v4/`,
`process_form/`, `repl.rs`); every superseded doc carries a banner; `agent.md §2.2`
describes the form-count rule. 0606: the cut is mechanical-and-behaviour-invariant
(golden REPL e2e green, zero library-baseline diff, no `repl/` file over ~1,500 lines).
All design-only this phase — Phase-5 `/dev` (src/) implements 0604's fix + 0606's move;
`/design` (int) updates the int.md/CLAUDE.md maps with the move.

### /arch — 0583 design + Principle 24 + R-2 builder (2026-07-15, COMPLETE)

**Task**: execute Phase-2 "Next skills" item 1 — author the 0583 working design
doc, Principle 24, the BC edits; land the R-2 builder; pin the W0 producer diff.

**Landed** (two commits on main):
1. **R-2 ADT-entry builder** — `cranelisp_types::{AdtCtorSpec, build_adt_entries}`
   (`crates/cranelisp-types/src/adt_build.rs` + 4 unit tests; additive, no
   consumers; no serde/cache impact; `public-api.txt` regenerated +16 lines;
   `interfaces.md` §"ADT-entry builder" + BC §7 paragraph). Caller wiring
   (typecheck `adt.rs` + `src/bootstrap.rs` become thin callers) = ONE
   coordinated Phase-5 `/dev` change-set, behaviour-invariant.
2. **`design/arch/backend-keyed-consumer.md`** — the 0583 working design:
   one-carrier contract (§1: `resolved_targets` sidecar + 2 mono fields +
   REQUIRED `from_expr` param; per-kind "whichever storage key HIT" table),
   Rev-2 no-soft-fallback per-wave REJECT criterion (§1.2), backend `entry_at`
   end-state reader (§1.3), backend-synthesized-name treatment (§1.4),
   re-verified per-site inventory S1–S24 with wave assignment (§3 — the
   Phase-2 "26" reconciled; the SET binds, W3 grep gate is the criterion),
   four wave briefs (§4), the 0585 W2 guard (§7).
3. **W3 residual RULED** (§5): thread-carriers wins, executed as **typecheck
   = sole mono-view producer** (W0.b view totalization) — Phase-3 findings:
   the lenient arm's reach is full-spectrum (scoped-helper proof is FALSE for
   `__expr`/macro-clause bodies), synthetic bodies are `Span::SYNTHETIC` (span
   transport structurally unavailable → ctor identities populated DIRECTLY at
   synthesis, which also deletes match_codegen.rs:263/600's fallback need),
   and `jit.rs::compile_defn` has NO live caller (unit-harness only; stale
   rustdoc corrected in W3). `lenient_mono_from_expr` deletes in W3.
4. **Principle 24 "Resolve once"** authored (`principles/24-resolve-once.md` +
   index row + ALL FOUR import blocks arch/design/dev/review, same commit;
   **ratification = Phase-7 close**). BC §3 invariant 10 (backend pure
   keyed-lookup consumer) + BC §2 producer-obligation/0585 note +
   `overview.md` backend sentence + `design/arch/CLAUDE.md` row landed now
   (BC edits are not register changes).

**Pinned, NOT landed**: the full W0 producer diff (design doc §8) — carrier
fields, `from_expr` signature, typecheck `record_resolved_target` chokepoints,
W0.b totalization, backend test-harness sidecar population, and
`CACHE_SCHEMA_VERSION` **18→19** — ONE coordinated Phase-5 `/dev` deployment
(cross-crate atomicity: the signature change + bump must ride the typecheck
producer; carrier fields alone were deliberately NOT pre-landed).

**Acceptance/refs**: suite untouched by the landed change-set (additive;
`cargo check --workspace` clean; types unit tests green). Phase-2 impact table
refined honestly in §5: W0 grows by the lenient-builder relocation (types) +
the backend `lib.rs:905` view-selection flip (backend-internal); "W1–W3 zero
baseline movement" claim preserved.

**Interface completeness for `/qa`**: CONFIRMED — the design doc §9 enumerates
the acceptance surface (per-site checklist §3 = per-wave flip sets; §1.1
hard-miss negative families; §1.2 REJECT criterion; §4 per-wave verification
obligations incl. W0 byte-identity and the W2 0585 value-position × {mint,die}
matrix; §6 R-2 behaviour-invariance). `/qa` can draft the 0583 per-wave
acceptance rows from it directly.

**Next skills**: per Phase-2 §"Next skills" — `/design` (typecheck) 0590 +
R16/R17 proposal; `/design` (int) 0604/0607/0606; `/qa` acceptance rows; then
`/sprint` Phase-4 wave pinning (§8 serial chains; W0.a+W0.b are one schema
window).

### /qa — sprint-wide failing-test plan (2026-07-15, COMPLETE; Phase-3 exit gate MET)

**Plan location**: [historical QA plan](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md) §"Sprint 110" (the drafting spec
`/testing` authors to in Phase 5). Risk register: `tests/plan/risks.md`
§"S110 risk read" (10 entries, S110-1…S110-10). Vocabulary add:
`class=shared-state-write-race` (tests/CLAUDE.md, per 0604 §Acceptance 4).

**Per-bucket row counts** (PLAN §S110):
- §A 0583: 6 W0 rows (invariance + CLIF byte-identity + cache 18→19 +
  totalization pins + the **W1 harness pin** KC-W0-6, blocking for W1) +
  10 kind-coverage verification rows (KC-K1…K10; verify-first, KC-K10
  operator-as-value the likely new cell) + 6 hard-miss negative rows
  (KC-N1…N6, **unit-tier by construction** — post-W0 a well-formed program
  cannot produce a missing carrier, so the loud-miss families are backend
  unit-harness fixtures, enumerated per the S108 Inc2 rule; KC-N6 is the
  local-variable false-positive fence) + 4 W3 rows (grep gate as structural
  acceptance, no-live-lenient pins, S19/S20 residue).
- §B 0585: 6-position × {mint, die} matrix; **the missing REDs are
  VP-3/4/5 (if-branch / match-arm / vector-element)**; KC-N5 is the arch
  ruling's loud backstop leg.
- §C 0590: 10-row behaviour-tightening matrix (bare/qualified/unknown ×
  trait-sig/HKT-sig/HKT-impl) — TX-1 the tightening positive RED, TX-5/TX-6
  the fabrication-deletion negative REDs, TX-8/TX-9 = FV-13/FV-14 must-hold
  fences; **blast-radius scout pinned BEFORE the flip** (`/dev` executes).
- §D R16/R17: the 2 committed REDs are the acceptance (RD-1/RD-2 flip);
  **RD-3 is the new load-bearing negative** — arg-directed dispatch result in
  an ordinary value position must not be flagged (the exact S109-revert
  cell), authored FIRST; 3-item typecheck/int unit enumeration; gated on
  `/arch` ratifying 0611.
- §E 0605: gate design CONFIRMED with two refinements — (1) enumeration is
  **RECURSIVE** public modules (top-level-only would miss `num.bits`, the
  0604 blast radius; `(mod- …)` subtrees excluded, which covers `.test`),
  (2) shape = **ONE enumerating test, per-module `--run` subprocess loop,
  aggregated all-failures report** (a generated test-per-module needs a
  hand-list, which rots). SG-2 = the `agent_flag_errors_on_non_agent_build`
  build-interleave infra fix, same wave.
- §F 0604: **attribution correction LANDED** in
  `tests/plan/s109-attribution-index-feed-race.md` §2 (mutate-live seam
  S91-cured; prime suspect = the shared-cache §25.5 write channel; the
  `--no-cache` boundary reconciled — it excludes stale-content, not the
  intra-session artifact race). 7 acceptance rows; IF-1 = the ≥25×
  locate-FIRST trace sweep gating the fix, with an explicit re-scope arm if
  the writer proves foreground.
- §G vec-assoc: repro-owed is **DISCHARGED** (committed S109,
  `tests/vec_assoc_param_mutate_return_uaf.rs`, reduced to 2 lines,
  stdlib-free, rc-miscount/premature-free evidenced); 5 rows = the 2 RED
  flips + unit enumeration + **VA-4 polarity-inversion fence**
  (`vec_cow_value_use_leak.rs` must stay green) + CLIF-first triage note.
- §H C-4: repro DISCHARGED (committed S109,
  `multi_arity_call_from_main_batch_no_main_neg`); attribution triage note
  written (int batch-entry candidate, two-hypothesis discrimination, explicit
  re-attribution arm if the seam lands in typecheck); 3 rows.
- §I 0609 phantom shim: **VERDICT — UNREACHABLE post-0571 → `/dev` DELETES
  the shim** (PLAN §I records the three-leg basis: MacroInMem/Type gaps have
  no live producers; the sole child-path synthesis is `lookup`'s probe whose
  post-0571 gap selection surfaces the abs gap; the residual abs-hard-error
  arm probed empirically in 4 shapes — the honest visibility error surfaces
  every time). 3 deletion pins, incl. **D-3: the recommended structural
  closure** (propagate the abs probe's hard error at `checker.rs:1325`,
  making the child gap unproducible — converts the one empirical leg to
  structural).
- §J R-2: 4 behaviour-invariance rows (writer-twin check via the existing
  DC suite = the must-hold set; mirror-deleted `/review` criterion;
  slot-allocation-stays-caller-side unit pin).
- §K 0606/0608/0610: invariance gates only (Rev-3 — zero library-baseline
  movement, golden-REPL byte-identity, unit tier green); no new rows.

**e2e-vs-unit enumeration**: the plan's central call — 0583's hard-miss
negatives are unit-tier by construction (with the KC-N6 fence), the flip
positives ride the EXISTING e2e suite as invariance guards (verify-first
kind sweep), and W0 invariance gets a CLIF byte-identity harness across the
six lenient entry classes. Every unit deferral is enumerated in its row.

**Coverage-gap findings**: (1) operator-as-value (KC-K10) likely has no e2e
cell — author before W2; (2) the S109 AL-3/AL-4/private-member diagnostic
rows must be verified-authored before the 0609 shim deletion (D-1); (3)
0585's if/match/vec cells confirmed absent from
`generic_value_use_mono.rs` — the named missing REDs; (4) SG-1 top-level-only
would have been a false gate — recursive enumeration required.

**Phase-3 exit gate: CONFIRMED** — the design surface (`backend-keyed-consumer.md`
§9 + the two typecheck notes + the int isolation contract) is sufficient to
draft every failing test sprint-wide; `/testing` has a complete authoring
order (PLAN §S110 "Phase-5 sequencing note"). → `/sprint` Phase-4 wave org.

### /testing (P5-S1) — QA-first failing set (2026-07-15, COMPLETE)

Authored the sprint-wide failing e2e set from PLAN §S110, failing-not-ignored,
RED-for-right-reason at HEAD. Full suite: **4557 tests, 4544 pass, 13 fail, 1
skip** (~81s). Every RED traces to an in-scope S110 row or a pre-existing open
defect — **no genuine regressions**.

**6 NEW REDs authored (RED-for-right-reason confirmed):**
- **§B 0585 VP-3/4/5 die legs** (`generic_value_use_mono.rs`):
  `generic_value_in_if_branch_indeterminate_neg`,
  `…_in_match_arm_indeterminate_neg`, `…_as_vec_element_indeterminate_neg` — each
  leaks `undefined variable: gcount` at codegen instead of the §3.11 ambiguity
  (`check-gate-leak`); land green under W2. The 3 MINT legs
  (`…_mints_and_runs`) are GREEN (pin S109 0571.2's fix; must-hold).
- **§C 0590 TX-1** (`spec_07_traits.rs`) `trait_method_sig_bare_user_type_resolves`
  — bare user type in a trait-method sig errors `unknown type: MyType`
  (mirror-1 `wrong-reject`); green post-convergence.
- **§C 0590 TX-5** `hkt_trait_sig_unknown_named_errors_neg` — an unknown Named in
  an HKT trait sig is silently fabricated (deftrait "succeeds"); must ERROR
  post-convergence (mirror-2 `silent-accept`).
- **§E 0605 SG-1** (`stdlib_conformance.rs`, new file)
  `stdlib_all_public_modules_compile_and_run` — recursive public-module enum
  (37 modules; skips `prelude.cl` + `(mod- …)` subtrees, no hand-list) +
  per-module `--run` subprocess loop + aggregated report. **36/37 compile
  clean; `derive` FAILS** (`parse error … unexpected quasiquote form — should
  have been expanded`, derive.cl:5306). Surfaced signal per PLAN "report, don't
  skip" — see handoff below.

**GREEN pins/fences authored (must-hold across their waves):** RD-3
`arg_directed_dispatch_result_in_value_position_not_flagged` (the R16/R17
false-positive fence, `(let [r (add2 3 4)] r)` → 7); TX-8
`annotation_unknown_uppercase_named_still_errors_fence` (FV-13); TX-9
`trait_path_resolution_unaffected_by_mint_fence` (FV-14).

**Pre-existing S110-acceptance REDs verified RED-for-right-reason (flip at their
waves):** RD-1/RD-2 (`spec_03_types`), C4-1
(`multi_arity_call_from_main_batch_no_main_neg`), VA-1/VA-2
(`vec_assoc_param_mutate_return_uaf`; VA-2 = `corrupted double-linked list`
SIGABRT under `--link`). VA-4 inversion fence (`vec_cow_value_use_leak.rs`)
GREEN; IF-4 0604 twins GREEN (poison intact). D-1 diagnostic rows (AL-3/AL-4 +
`private_fq_member_errors_not_displays_mode_uniform_neg`) all GREEN — cover the
0609-shim-backstopped behaviour before deletion. KC-K10 operator-as-value
covered by existing `operator_as_first_class_value` (verify-first).

**Deferred to /dev unit tier (enumerated):**
- **TX-6** (0590 mirror-3, HKT impl method unknown Named) — NOT e2e-expressible
  well-formed: an impl-method type annotation inherits the trait's `(f a)`, so
  the fabricated empty-module ADT MISMATCHES rather than silently accepts,
  masking the mechanism. Unit obligation over `resolve_type_expr_hkt_impl`: (i)
  unknown Named leaf ERRORS `unknown type`; (ii) known in-scope Named resolves
  (positive control); (iii) error names the unknown type. Comment in
  `spec_07_traits.rs` records the enumeration.
- **KC-N1..N6** (0583 hard-miss families) — unit-tier by construction (a
  well-formed program never carries a missing carrier post-W0); enumeration is
  the PLAN §A.2 table, handed to `/dev` (backend harness) at the W1/W2 gate.
- **KC-W0-3** cache rows (18→19 stale-cache neg) — author IN the W0 change-set
  (the schema bump doesn't exist on HEAD; a RED now would be meaningless);
  DC-9/DC-14 template.
- **KC-W0-4/5/6, TX-10, RD unit set, IF-2, VA-3, C4-2, AB-1/AB-4, D-2/D-3** —
  `/dev` unit obligations per their PLAN rows (unchanged).

**Handoffs / flags to /qa + /sprint:**
- **SG-1 `derive` signal** → `/qa` attribution: `derive` (macro-support module,
  `(import [prelude [])`, quasiquotes in `defn-` bodies) fails to compile via
  `[*]` import with `unexpected quasiquote form — should have been expanded`.
  NOTHING in the corpus imports/uses `derive` today, so it is uninvoked. This is
  INDEPENDENT of the 0604 race SG-1 was expected to gate (it is a
  quasiquote-handling/parse failure), so SG-1 will NOT auto-green when 0604
  lands. `/qa` to attribute: real defect (→ `/dev`) vs enumeration refinement
  (exclude `derive`). Gate lands RED per the "report, don't skip" directive.
- **SG-2** (`agent_flag_errors_on_non_agent_build` build-interleave) → FLAGGED,
  not actioned. The interleave (an `--features agent` build clobbering the
  non-agent `target/debug/cranelisp` mid-suite) does not reproduce under a <!-- doc-check: literal reason="Untracked working path recorded as history" -->
  single-profile `cargo nextest run` (the standard suite compiles only the
  non-agent lane; the agent-feature tests are `#[cfg(feature = "agent")]`).
  Fixing/validating a nextest-profile/target-dir isolation needs the dual-build
  orchestration that isn't part of the standard run; an unvalidated
  `.config/nextest.toml` change risks the suite. Routed to `/qa`/`/dev` with the
  dual-build acceptance ("agent e2e family passes 3× consecutive, no retry").
- **IF-7 `class=shared-state-write-race` retro-tag** — applied WITH the 0604 fix
  (post-fix, per the row), not now.

### /qa (P5-S1 attribution) — SG-1 + SG-2 verdicts (2026-07-15, COMPLETE)

Both P5-S1 flags attributed; record `tests/plan/s110-attribution-sg1-sg2.md`;
FIXMEs 0613/0614/0615 filed; PLAN §E rows + risks.md (S110-10 amended, S110-11
added) updated.

**SG-1 (`derive`): REAL DEFECT — layered, two owners. NOT an enumeration
refinement.** The gate did its job; excluding `derive` would recreate the 0605
blindness.
- **Layer 1, compiler (`/dev`, FIXME 0613):** quote/quasiquote are NEVER
  desugared outside macro-clause compilation — sole production caller of
  `expand_quasiquotes` is `src/process_form/macro_clause.rs:53`, vs the stated
  desugar-on-every-form contract (frontend `lib.rs:48`,
  `design/frontend/frontend.md:127`); likely dropped in the S76 W-Macro
  migration. Minimal repro (stdlib-free, REPL ≡ `--run`):
  ``(defn helper [x] `(if ~x 1 0))`` → `unexpected quasiquote
  form — should have been expanded`. This is what derive.cl:5306 (line 166,
  first `defn-` template) hits — no macro invocation involved. One-line /spec
  user confirmation requested (0613); default disposition is the fix.
- **Layer 2, stdlib (`/stdlib`, FIXME 0614):** fixing layer 1 does NOT green
  the gate — derive.cl's macros call ~30 same-module `defn-` helpers, which
  §9.3.4 forbids and the compiler ENFORCES (probe-verified diagnostic). The
  module has never compiled on the v4 pipeline; its S87 tail comment
  mis-attributes the failure.
- **Disposition:** gate stays RED, failing-not-ignored, tracing to 0613+0614.
  **Fix-vs-carry: CARRY both to S111** (uninvoked module, broad sprint, 0613
  wants a small seam ruling — int chokepoint vs inside `build_form`; `/sprint`
  may pull 0613 into W-SRC if slack). In-sprint obligation: `/testing` commits
  the 1-line narrow repro + quote-family matrix (0613 §/testing request).

**SG-2 (`agent_flag` interleave): build-artifact provenance race — `/testing`
infra, FIX in-sprint (rides the planned W-GATE lane). FIXME 0615.** The
harness hardcodes `target/debug/cranelisp` (`e2e.rs:368–371`); the agent lane <!-- doc-check: literal reason="Untracked working path recorded as history" -->
rebuilds that SAME path, so an interleaved `--features agent` build swaps the
binary mid-suite and feature-OFF guards exec a feature-ON binary. Deterministic
in binary provenance — not an assertion flake (forbidden dispositions don't
apply). Fix shape: agent-lane `CARGO_TARGET_DIR=target/agent` via a committed
launcher script + lane-aware binary resolution in `materialise()` — a nextest
setup-script ordering fix alone CANNOT cure a between-invocations race.
Acceptance: /testing's 3×-consecutive bar + a deliberate dual-build clobber
check, scheduled when no other agent is testing. **Separate root from 0604**
(build substrate vs runtime SharedState) — not folded.

### /dev (W0) — 0583 producer change-set (2026-07-15, LANDED)

ONE coordinated cross-crate deployment across `cranelisp-types` +
`cranelisp-typecheck` + `cranelisp-backend`, per `backend-keyed-consumer.md` §8.
**Suite: 13 pre-existing S110 REDs UNCHANGED (zero new failures); +2 new unit
rows GREEN** (`cache_v18_meta_rejected_after_resolved_target_carriers`,
`var_and_apply_carry_resolved_target_from_sidecar_keyed_by_span`).
`public_api_relocations` flips GREEN (types baseline regenerated). Backend +
typecheck `public-api.txt` = ZERO movement (verified). Behaviour-invariant by
construction — carriers ride UNREAD until W1.

**Landed (W0.a — carriers + producer + schema):**
- `cranelisp-types`: `MethodResolutions.resolved_targets` span-keyed sidecar
  (`check.rs`); `MonoExpr::{Var,Apply}.resolved_target: Option<FQSymbol>`
  (`#[serde(default)]`); `from_expr` gains the REQUIRED `resolved_targets`
  third param (§10 unforgettable template), `Var`/`Apply` arms populate by span.
- `cranelisp-typecheck`: `record_resolved_target` writer at the `infer_var`
  F1 chokepoint (`checker.rs`), recording the terminal STORAGE FQ for EVERY
  table-resolved reference kind (any `ModuleEntry::Def` — user fn, primitive,
  ctor, effect, extern, mangled/mono variant); env-shadow gate skips locals.
  Sidecar threaded through `FormCheckResult`/`ModuleCheckAccumulator` +
  `build_concrete_codegen_view` + the finalize codegen-view rebuild + the
  `monomorphise_call` direct `from_expr` — exact mirror of `pattern_ctors`.
- `cranelisp-backend`: `CACHE_SCHEMA_VERSION` **18 → 19** (same change-set);
  test-harness `from_expr` callers updated.
- Baseline: `cranelisp-types/public-api.txt` regenerated (2 mono fields +
  sidecar + `from_expr` signature + the §5 `lenient_from_expr` relocation) —
  matches the /arch-pinned §8 diff exactly, nothing beyond it.

**Landed (W0.b — partial, the SAFE clauses):**
- `lenient_mono_from_expr` RELOCATED to `cranelisp_types::MonoExpr::lenient_from_expr`
  (beside `from_expr`, same two REQUIRED sidecar params) — ONE home for view
  construction. The backend entry point is now a thin delegator (byte-identical:
  empty sidecars ⇒ `None` carriers, exactly as before).

**Landed (R-2 — typecheck half):**
- `adt.rs::register_type_def_with_ctor_infos` rewired onto
  `cranelisp_types::build_adt_entries` (thin caller: pre-allocates GOT slots +
  builds `AdtCtorSpec`s, inserts returned pairs — `Def`/`TypeDef` verbatim,
  bare `Import` aliases through the extracted §8.6.5 contest classifier
  `install_bare_ctor_alias`; product accessor synthesis kept as the
  typecheck-only follow-on). The dead `register_constructors` + `CtorBuild.tag`
  deleted; `build_constructor_scheme` demoted to `#[cfg(test)]`. Behaviour-
  invariant — all adt/DC/exemplar suites GREEN, ZERO cache impact (entry shapes
  unchanged). `src/bootstrap.rs`'s half wires in the src/ track later (per
  dispatch).

**DEFERRED within-W0 (flagged to /arch + /sprint — NOT improvised):** the W0.b
**full totalization flip** — backend `lib.rs:905` view-selection hard-error arm
+ typecheck populating `codegen_view` for ALL codegen-reached entries
(ctors/accessors) + synthetic-body `resolved_ctor`-at-synthesis. Rationale: the
flip retires the `requires_codegen_view` bypass and makes `lib.rs:909` a hard
error, which requires typecheck to view-populate Constructor-kind entries across
new registration seams. Its shippability gate is **CLIF byte-identity**, and I
have no automated byte-identity harness to verify the flip (KC-W0-2 is
`/testing`'s W0 deliverable). Improvising it risks a silent codegen regression
the passing suite would not catch (suite-green ≠ byte-identical CLIF). **W1/W2
do NOT depend on it** — they consume the `resolved_target` carrier, which IS
delivered; only **W3**'s deletion of `lenient_mono_from_expr` depends on the
totalization. Recommend it lands as a follow-on W0.b change-set gated on the
KC-W0-2 golden-CLIF harness, before W3. `lenient_from_expr` is already relocated
so that follow-on is a backend-`lib.rs` + typecheck-view-population edit only.

### /review (W0) — 0583 producer change-set review (2026-07-15, COMPLETE)

Reviewed `41fab350` against `backend-keyed-consumer.md` §1/§3/§4/§8/§9. **Verdict:
NOT clean to build W1 on as sequenced** — the crate-level machinery is sound and
behaviour-invariant (keep it), but the producer is incomplete on three reference
legs and the W0.b deferral under-claims W1's dependency. Two Blockers filed:

- **Blocker — FIXME 0616 (`target: /dev`, typecheck): producer records only a
  subset of the resolutions `lookup` performs.** (1) NO Apply-span writer exists —
  all dispatch-selection seams write `resolved_calls` only, so
  `MonoExpr::Apply.resolved_target` is structurally always `None`; post-W1 every
  trait-method/sig-dispatch/auto-curry call (incl. operators) hard-fails.
  (2) Self-recursive references are filtered by the env-shadow gate
  (`body.rs:652` binds the defn name as a local) — every recursive fn hard-fails
  at W1; the `record_user_fn_ref` self-edge skip must NOT be mirrored here.
  (3) Dotted `Type.member` refs resolved via `resolve_dotted_member_entry` (the
  home-module probe) are invisible to `record_resolved_target`'s narrower
  `scope_resolve` re-probe — a type-only import + `(Maybe.Some 3)` gets no
  carrier. Root cause shared: the writer is a SECOND, narrower resolution probe
  instead of capture-at-the-resolving-seam (§1.1's binding property; Principle
  24 applied to the producer itself). Same-sprint fix: W0 top-up change-set in
  the same schema-19 window (0472 precedent), before W1.
- **Blocker — FIXME 0617 (`target: /sprint`): W0.b flip must precede W1, not
  merely W3.** Lenient-built bodies (generic templates, `__expr` disp-3,
  macro-clause — §5 finding 1: full reference-kind spectrum) get EMPTY sidecars
  from the backend delegator; W1's flipped sites serve those bodies and Rev-2
  forbids the per-body hybrid. Re-pin: KC-W0-2 harness → W0.b flip → W1.
- **Important:** (a) `resolved_target_fq`/`def_terminal_fq` is a verbatim mirror
  of `resolve_user_fn_ref_fq`/`user_fn_fq_of` and `infer_var` now resolves the
  same name up to 3× — consolidate (folded into 0616). (b) Backend unit-harness
  fixture sidecars are still EMPTY maps (design §4 pinned population into W0;
  it moved to `/testing` Stage-1 KC-W0-6) — W1 additionally gates on that landing.
- **Minor:** `adt/tests.rs` scheme-shape tests now pin the `#[cfg(test)]`
  replica of `build_constructor_scheme`, not the production derivation inside
  `build_adt_entries` (builder has own coverage; replica can drift).

Verified clean: carrier contract exactly matches the §8 pinned diff (types
baseline: sidecar + 2 mono fields + `from_expr` −1/+1 + `lenient_from_expr`,
nothing beyond; backend/typecheck baselines zero movement); `from_expr` third
param is structurally unforgettable and all call sites thread it; W0 is
write-only (zero production backend reads of `resolved_target`; all `None`
constructions sit in `#[cfg(test)]`); no soft fallback anywhere (Rev-2 clean);
schema 18→19 correct with the KC-W0-3 stale-cache guard (const-asserted) +
CLAUDE.md updated; R-2 rewiring verified faithful arm-by-arm — `build_adt_entries`
reproduces tag order, GOT-slot order, scheme shapes, product facet + docstring
fallback, entry ordering, and `install_bare_ctor_alias` EXTRACTS (does not fork)
the §8.6.5 contest classifier; the `register_constructors` mirror is actually
deleted; lenient relocation is byte-identical (empty sidecars ⇒ `None`).

Next skills: `/dev` (typecheck, 0616 top-up), `/sprint` (0617 re-pin), then
`/testing` KC-W0-2/KC-W0-6 before the W0.b flip and W1.

### /dev (W0.1) — 0616 producer top-up (2026-07-15, LANDED)

Resolved Blocker FIXME 0616 (the three carrier legs the W0 writer missed) +
folded in the "Resolve once" consolidation. Typecheck-internal, value-only —
**same schema-19 window** (no `CACHE_SCHEMA_VERSION` bump), zero public-API
movement, behaviour-invariant (carrier still WRITE-ONLY — nothing reads
`resolved_target` until W1). Applied "recording happens where resolution
happens" (§1.1), NOT a parallel re-probe.

- **Leg 1 (Apply-span dispatch writer).** New `dispatch_target_fq` +
  `record_dispatch_target` beside `resolved_call_to_fqsymbol` (single-sourced
  module derivation — the `callees` projection, extended with the `BuiltinFn`
  arm the operator leg needs). Wired at EVERY dispatch-selection seam that
  writes through `state` (infer.rs 655/845/912 trait/primitive + deferred +
  value-position; register.rs multi-sig; mono_collect.rs sig-dispatch ×2 +
  auto-curry) AND the three mono-recheck seams writing the per-instance local
  `resolutions` (monomorphise.rs self-recursion + inner-constrained +
  inner-parametric-hop). `finalize_mono_codegen_view` now reads
  `resolved_targets` from the PER-INSTANCE `resolutions` (the enclosing map
  carries no mono-time dispatch selections — `f$Int`/`f$Float` collide at one
  template span); `pattern_ctors` stays on the enclosing map (instance-invariant).
  `(+ 1 2)` → `primitives/add-i64` at the Apply span (the named W1 failure).
- **Leg 2 (self-recursion carve-out).** New `CheckState.current_defn`
  (installed by `check_defn_body`, torn down on exit; deliberately NOT during
  the mono/impl recheck — its self-dispatch is the leg-1 SigDispatch writers).
  `record_reference_target` records the enclosing defn's own storage FQ for an
  env-shadowed self-reference — explicitly diverging from the `callees`
  self-edge skip (the two feeds' gates are semantically different).
- **Leg 3 (dotted `Type.member`).** New `resolve_dotted_member_fq` +
  `dotted_member_identity` core (single-sources the entry + FQ readers,
  Principle 7); `infer_var` records `(fqtn.module, member_key)` for a dotted
  ref (invisible to the bare-name `scope_resolve`). Feeds only `resolved_targets`
  (dotted refs are `callees` residue).
- **Consolidation (the Important mirror).** Deleted `resolve_user_fn_ref_fq`/
  `user_fn_fq_of`/`resolved_target_fq`/`def_terminal_fq`/`record_user_fn_ref`/
  `record_resolved_target`; `infer_var` now resolves each name ONCE via
  `resolve_ref_target` → records `resolved_targets`, derives the `callees` edge
  as a `UserFn`-filtered projection (Principles 7/24). `def_resolved` is the ONE
  chain-follow both feeds + the `BuiltinFn` home probe share.

Pins (typecheck `#[cfg(test)]`, one per leg): `resolved_target_operator_call_
carries_primitive_fq_at_apply_span`, `resolved_target_self_recursion_carries_
own_fq_at_var_span`, `resolved_target_dotted_ctor_carries_member_key_at_var_span`.
Suite: **4562 run, 4549 pass, 13 fail (the unchanged pre-existing S110 REDs),
1 skip** — +3 new green pins, zero new failures. `cargo check`/`--tests`/clippy
clean (added `#[allow(clippy::too_many_arguments)]` to the two seams that grew a
param). `cranelisp-types`/typecheck/backend baselines: zero movement.

§1.1 deviation flagged to `/arch` (do-not-improvise): `dispatch_target_fq`
derives the TraitMethod/SigDispatch module from `resolved_call_to_fqsymbol` =
`current_module` (the shipped `callees` model, whose own rustdoc notes the
pending "Step 5: look up the impl's defining module"). For a **cross-module**
user trait-method dispatch (impl in module B, called from A) the mangled entry
lives in B while the carrier records A — the backend's W1 keyed read would
entry-miss. This is a PRE-EXISTING modelling gap shared with `callees` (masked
today by the backend's global-fallback scan), NOT introduced here; W1's keyed
read is where it surfaces. Recorded for `/arch` to rule on the correct
storage-module derivation before W1 flips the trait-method leg.

### /arch (W0.1 cross-module ruling) — storage-module derivation RULED (2026-07-15)

Ruling authored into `design/arch/backend-keyed-consumer.md` **§1.1.1** (per-leg
derivation rules + completeness sweep + pinned types diff); Decision 0045
amended in place; `design/arch/CLAUDE.md` synced.

**The ruling.** Trait-impl method `Def`s live in the **impl-WRITER's module**
(ground truth verified: `finalize_impl_method_writeback` writes via
`current_symbol_table_mut` after the module restore, `impl_check.rs:514–518`;
only the `TraitImpl` SHELL goes to the trait's home). This placement is
structurally FORCED — `compile_to_module` hard-errors unless a compiled defn's
entry + GOT slot are in the compiling module's own table (backend
`lib.rs:939–947`), and the method bodies compile in the writer's batch — so
D45's method-co-location clause is **amended**, not enforced. The writer's
module is knowable at the dispatch seam only from the shell ⇒ a
`cranelisp-types` change IS needed (PINNED, not landed — enum-field additions
force cross-crate atomicity): `ModuleEntry::TraitImpl.impl_module` (durable
discovery→storage pointer, written from `state.current_module` at the shell
construction) + `ResolvedCall::TraitMethod.impl_module` (resolution product,
populated by `try_resolve_trait_method` from the exact-key shell probe;
consumers read, never re-derive — resolves the callees.rs "Step 5" note AND
repairs the S101 reverse-index edges for cross-module trait calls). Both
required fields, no serde default; **same schema-19 window, no new bump**.

**Completeness sweep (the load-bearing part; full table in §1.1.1):** all
mono-minted SigDispatch legs are CORRECT (record `current_module` where
`register_mono_entry` stores — caller's table, verified ×4); overload
SigDispatch correct-by-reach (the pending gate is run-local — cross-module
multi-sig dispatch doesn't exist today, a latent pre-existing language gap,
not a 0583 blocker); Var-leg user fn / primitive / ctor / dotted / effect /
extern / self-recursion / synthetic all correct. **Two MORE producer gaps
found**: (a) AutoCurry plain leg records `{current_module, target}` for
possibly-imported targets — fix by transporting the callee Var's
already-recorded carrier through `pending_auto_curry` (resolve-once,
shadow-correct); (b) the fn-value mono rewrite (`mono_collect.rs:79–88`)
renames the AST Var without updating `resolved_targets[arg_span]` — post-W2
the 0585 guard would hard-fail a valid program; fix = sidecar insert at the
rename.

**`/dev` action (W0.1b — fix, NOT fold into W1):** one coordinated `/dev`
change-set (typecheck-led; types + typecheck + `src/repl.rs::impl_entry`
fixture): the two `impl_module` fields + writer at the shell construction +
`try_resolve_trait_method` population + `dispatch_target_fq`/
`resolved_call_to_fqsymbol` reading the field + the AutoCurry and
fn-value-rewrite fixes; types `public-api.txt` regen + `interfaces.md` +
rustdoc in the same change-set; one unit pin per fixed leg (cross-module
trait dispatch; imported-target curry; fn-value rewrite). **W1 is GATED on
W0.1b** — the gap is broad, not corner-case: every non-primitive impl of a
prelude-provided trait called from user code entry-misses (the 0185
short-circuit covers only the primitive operator table), and every curry of
an imported fn misses. Recommended order: **W0.1b → KC-W0-2/KC-W0-6 → W0.b →
W1** (W0.1b slots into the existing W0-completion front; Rev-2 forbids
discovering producer gaps via backend hard-misses, and W1 is backend-narrow
while this fix is cross-crate).

Next skills: `/dev` (typecheck, W0.1b per the §1.1.1 pinned diff), then
`/review` (narrow, typecheck+types), then the W0-completion front as re-pinned.

### /dev (W0.1b) — cross-module storage-module fix (2026-07-15, LANDED)

Landed `/arch`'s §1.1.1 ruling as ONE coordinated types+typecheck+int change-set,
**same schema-19 window (no `CACHE_SCHEMA_VERSION` bump)** — verified the
reasoning holds: the two enum-field additions force cross-crate atomicity, but
they land inside the schema-19 window and `BUILD_ID` staleness + the 0472
precedent cover dev-cache skew (no serde meaning-change to an existing field;
new required fields on fresh builds only). Behaviour-invariant — the carrier is
WRITE-ONLY until W1, so the suite holds the **13-RED baseline** exactly.

Per-leg:
- **Trait-method (main).** `ModuleEntry::TraitImpl` gains `impl_module:
  ModuleFullPath` (required, no serde default; rustdoc = amended D45: shell =
  discovery record at the trait's home, `impl_module` = where the bodies live),
  written from `state.current_module` at the shell construction
  (`impl_check.rs` — verified current is the WRITER there, before the per-method
  module switch). `ResolvedCall::TraitMethod` gains `impl_module` (required),
  populated by `try_resolve_trait_method` via a new
  `checker::impl_module_in_home` helper (exact canonical-key probe
  `impl${fq_for_mangle}${fq_trait_name}` at the trait home, bare-name fallback
  for the intrinsic-receiver head skew; degrades to `current_module` only on a
  pathological miss). `resolved_call_to_fqsymbol` now READS `impl_module` (the
  callees.rs "Step 5" answer — also repairs the S101 reverse index for
  cross-module trait calls). SigDispatch mono legs untouched.
- **AutoCurry plain leg.** `pending_auto_curry` widened with the callee `Var`
  span; `resolve_auto_curry` transports the callee's already-recorded
  `resolved_targets` carrier for a plain-fn curry (resolve-once, shadow-correct;
  `None` for a local target), replacing the wrong `{current_module, target}`
  derivation. Trait/builtin curries still derive from the inner resolution.
- **Fn-value mono rewrite.** `pass4_monomorphise` inserts `{current_module,
  mangled_sym}` at `arg_span` alongside the `rename_var_at_span` — so the W2
  0585 keyed read sees the minted instance's storage, not the slot-less template.

Cascade: `into_concrete` arm, `src/repl.rs::impl_entry` fixture, `check/tests.rs`
serde-roundtrip + typecheck/backend test constructors, `cranelisp-types/CLAUDE.md`
+ backend CLAUDE.md already at schema-19, `public-api.txt` regen (+2 lines, the
two new fields only). One unit pin per fixed leg (all green):
`traits::dispatch::tests::resolved_target_cross_module_trait_method_records_impl_writer_module`,
`program::tests::resolved_target_autocurry_imported_target_records_targets_home`,
`program::tests::resolved_target_fn_value_mono_rewrite_carries_mangled_carrier`.
Suite: **4565 run, 4552 pass, 13 fail (unchanged S110 REDs), 1 skip** (+3 pins,
zero new failures). `cargo check --workspace --tests`/clippy clean.

**§1.1.1 deviation flagged to `/arch` (do-not-improvise): ONE plumbing step
beyond the literal leg-3 insert.** The design attributed "the carrier reaches
codegen" for the fn-value rewrite to W0.b's view-totalization. But the enclosing
concrete defn's `codegen_view` is ALREADY rebuilt post-mono at
`finalize_annotations_and_publish` (`finalize.rs`) from the RENAMED AST +
`accumulator.resolved_targets`; the only missing plumbing was that
`sweep_post_pass_outputs` discarded `state.method_resolutions.resolved_targets`
(swept only `resolved_calls`), so pass-4 carriers never reached the accumulator.
I extended the sweep to carry `resolved_targets` into the accumulator (behaviour-
invariant — the field rides unread until W1). This makes the leg-2 finalize-drain
and leg-3 fn-value carriers reach the EXISTING enclosing-view rebuild NOW (and is
what makes the leg-3 pin observable). The LENIENT/synthetic-body totalization
(`Span::SYNTHETIC` bodies, ctor/accessor direct population) remains W0.b as
ruled. `interfaces.md` is `/arch`-owned — the two new fields likely want a
one-line narrative there (`ResolvedCall`/`ModuleEntry` sections); FLAGGED, not
edited.

### /review (producer W0.1+W0.1b) — 0583 producer gate review (2026-07-15, COMPLETE)

Reviewed `635f364b` (W0.1) + `144828d1` (W0.1b) against `backend-keyed-consumer.md`
§1.1/§1.1.1/§8, narrow to typecheck+types. **Gating verdict: GO — the producer is
complete and correct to build W1 on.** Zero Blockers. All targeted probes green
(the 6 carrier pins + the 17 `callees_*` guards); 13-RED baseline asserted by both
commits, not re-run (per dispatch).

**Storage-module correctness (the W1-gating check) — verified per leg:**
- **Trait-method**: the shell write (`impl_check.rs:153–167`) goes into
  `trait_home`'s table via `symbol_table_mut_in` while `state.current_module`
  is UNTOUCHED — it IS the writer's module there (the D1 trait-home switch
  happens later, only around default-method BODY checks, and
  `finalize_impl_method_writeback` runs after the unconditional restore at
  `impl_check.rs:520–524`, writing via `current_symbol_table_mut` = writer).
  **Explicit, default, and HKT methods all land through that ONE writeback
  tail**, so `impl_module` names the true storage for every method class.
  Cross-module shapes checked: trait T / impl B / caller A (three distinct) —
  shell at T carries B, probe roots at T, carrier `{B, mangle}` ✓;
  re-exported trait refs (chain-follow terminates at T regardless of path) ✓;
  prelude-trait impls from user code (the §1.1.1 named-broad case) ✓.
  No latent W1 hard-miss shape found.
- **The `impl_module_in_home` probe**: the exact key
  (`impl${fq_for_mangle}${fq_trait_name}`) matches the writer key whenever the
  S102 mangle lock-step holds — the SAME condition for the call to resolve at
  all, so an exact-probe miss on a valid program implies the bare fallback,
  whose predicate is IDENTICAL to `has_impl_in_home`'s (which just returned
  true over the same table) — so the fallback cannot record a module the
  existence check didn't ground, and the `degrade to current_module` arm is
  dead in practice (Suggestion: a debug trace on it; silent-wrong if ever live).
  Bare-name collisions (a/Point vs b/Point) discriminate on the exact key for
  ADT receivers; the colliding-miss shape also breaks the mangle, i.e. the
  program is already invalid and W1 fails it LOUDLY — acceptable.
- **AutoCurry plain leg**: callee-span transport verified shadow-correct
  (reads only what `infer_var` recorded; `None` for locals) and correct across
  all three drain seams (per-defn, mono-recheck under the swapped per-instance
  map, finalize) — the map read always targets the map the callee Var wrote. Pinned.
- **Fn-value mono rewrite**: sidecar insert at `arg_span` with the caller's
  module matches `register_mono_entry` storage; pinned.
- **Mono legs**: `record_self_recursion_dispatch` + inner legs receive
  `current_module` AFTER `recheck_body_for_mono`'s restore — matches storage ✓.

**The flagged W0.1b deviation (finalize.rs:667 sweep) — SOUND, not a mask.**
Post-pass carriers (pass-4 fn-value rename at `mono_collect.rs:88–104`;
finalize-drained auto-curry) land in `state.method_resolutions` AFTER the
per-form snapshots (which are superset CLONES, `body.rs:120/560`); the sweep is
the only bridge into `accumulator.resolved_targets`, and
`finalize_annotations_and_publish` (runs after the sweep, `finalize.rs:794→799`)
rebuilds every `Concrete` view from it (`finalize.rs:890/910`). HashMap-extend
is idempotent-overwrite: no drop, no double-count; the same-span rename value
correctly clobbers the stale template FQ. The lenient/synthetic totalization
correctly remains W0.b.

**Consolidation ("Resolve once") — CLEAN.** `resolve_ref_target`/`def_resolved`
is the ONE chain-follow; `callees` is a `UserFn` projection of the same
resolution; the deleted sextet is gone (grep: only doc-comment mentions remain).
Self-edge gates verified both right: carve-out writes `resolved_targets` only,
`callees` skip retained; all 17 `callees_*` guards green. `impl_module_in_home`
is NOT a resolver mirror — a keyed shell probe within the ALREADY-RESOLVED trait
home reading the resolution product (no chain-follow, no scan beyond the
pre-existing `has_impl_in_home` pattern). One corner behaviour change, in the
agreeing direction: a qualified `m/f` whose child-of-current-module candidate is
a non-`UserFn` Def no longer falls through to the absolute candidate for the
`callees` edge — the new stop agrees with `lookup`'s candidate order (the old
fall-through could record an edge to an entry the reference didn't type-check
against).

**Behaviour-invariance + baseline — CONFIRMED.** Carrier write-only (every
backend `resolved_target:` construction sits in `#[cfg(test)]`); types
`public-api.txt` diff = exactly the two `impl_module` lines;
`CACHE_SCHEMA_VERSION` = 19 unchanged; both new fields required, zero
`#[serde(default)]` (P18/P20) ✓.

**Findings filed** (neither gates W1 — advisory for `/sprint` disposition):
- **FIXME 0618 (`/arch`, Important)**: `interfaces.md` carries NO narrative for
  the W0 carrier fields OR the two `impl_module` fields — §1.1.1's pinned diff
  named it as riding the change-set; land before sprint close.
- **FIXME 0619 (`/dev` typecheck; Important + 3 Minor)**: (1)
  `builtin_storage_fq` resolves the JIT name through USER scope — a
  prelude-suppressed module with a local fn named `add-i64` + `(import
  [primitives [+]])` + `(+ 1 2)` records the user fn as the carrier for a call
  the backend emits as the primitive (wrong-dispatch at W1 on a narrow-but-valid
  shape; one-line kind-filter fix); (2) the self-recursion carve-out fires on
  any same-named LOCAL (`(defn f [] (let [f …] (f 3)))`) — harmless ONLY while
  the backend's locals check precedes the keyed read (the §1.1 pinned order; W1
  brief must keep it); (3) the AutoCurry plain-arm `callees` edge still derives
  the CALLER's module for an imported target (pre-existing; now contradicts
  `dispatch_target_fq`'s "carrier and callees agree" rustdoc); (4) typecheck
  `CLAUDE.md` still names the deleted `record_user_fn_ref`.
- **Coverage note (`/qa`/`/testing`)**: the cross-module trait pin exercises the
  READ half via a synthetic shell; the WRITER half (a real `(impl)` for an
  IMPORTED trait ⇒ shell `impl_module` = writer ≠ trait_home) is verified by
  source reading but not pinned end-to-end — a cheap 3-module pin would close it
  (W1's hard-miss e2e catches it loudly regardless).

Next skills: `/sprint` (dispose 0618/0619; advance the W0-completion front —
W0.2 KC-W0-2/KC-W0-6 → W0.b flip → W1 as re-pinned), `/arch` (0618), `/dev`
(typecheck, 0619 — can ride any pre-W1 typecheck slot).

### /testing (KC-W0-2) — the W0.b golden-CLIF byte-identity gate (2026-07-15, LANDED)

Built the W0.b shippability gate: `tests/golden_clif_w0b.rs` + corpus/goldens
under `tests/fixtures/clif_w0b/` (MANIFEST there). GREEN at HEAD (producer state
`144828d1`); 5 tests, 0.13s. **Gate name for the W0.b `/dev` wave:**
`cargo nextest run --test golden_clif_w0b` (test prefix `golden_clif_w0b_*`).

**Five live lenient classes pinned** (each an isolated free-standing fixture;
frames byte-verbatim, sorted, via `CRANELISP_CODEGEN_DUMP='*'` + `--run
--no-cache`, the L-B1 capture contract):
1. ctor `Def` synthetic body — `user::Box.MkBox`
2. synthesised accessor — `user::Point.x/.y`
3. `f$Var` multi-sig variant — `user::pick$Int`, `user::pick$Int+Int`
4. `__expr` §3.11.2-disposition-3 — `user::__expr`
5. non-concretized macro-clause — `user::__macro_twice_clause_0`

**Normalization = byte-verbatim, NO canonicalization** (the L-B1 precedent).
Admissible because the dump is DETERMINISTIC — the harness double-captures and
asserts identity BEFORE the golden compare, every run. Verified not a
false-green: a single value-number tamper reds the gate; restore greens it. A
RED under W0.b means real codegen drift (the wave is behaviour-invariant, so the
expected delta is EMPTY); re-baseline is scoped+attributed only, per MANIFEST.

**Class 06 "generic template reached by direct compile" is NOT in this e2e gate
— it is structurally backend-unit-only.** Pure `Polymorphic`/`Constrained`
templates are excluded from the codegen name-set (`src/worker.rs:896-902`) and
produce no `.o`; the only path that lowers a bare template is `jit.rs::compile_defn`,
which has ZERO live callers (all `#[cfg(test)]`; verified 2026-07-15, matching
design §5 finding 3). `tests/` being e2e-only, that class's byte-identity guard
IS the backend unit suite (folds into KC-W0-6 / W3 view-migration), not this gate.

**KC-W0-6 red-first answer (dispatch question):** the **backend unit suite reds
FIRST** on a missing carrier — it is the direct in-crate consumer with
hand-built fixture tables/exprs and NO live producer to populate sidecars, so a
W1 hard-miss flips it immediately (exactly what design §4 W0.a pins). This e2e
gate reds LATER and on a different signal — byte-DIVERGENCE in the live path,
which presupposes the typecheck producer actually ran. Sequence KC-W0-6
(fixture-sidecar population, incl. class-06's template fixtures) IN W0, before
W1, as already pinned.

### /dev (W0.b) — the totalization flip (2026-07-15, LANDED)

Made typecheck the SOLE mono-view producer for every codegen-reached body;
backend `lib.rs` view-selection now HARD-ERRORS on a `codegen_view: None`
(Principle 18) instead of rebuilding a lenient view. **Golden gate GREEN,
byte-identical per class; full suite = the 13-RED baseline UNCHANGED (zero new
regressions); no `CACHE_SCHEMA_VERSION` bump.**

**The flip mechanism (typecheck + backend).**
- `program::support::build_concrete_codegen_view` made TOTAL — strict
  `from_expr` first, `lenient_from_expr` fallback — so every concrete defn
  (incl. best-effort bodies whose strict view previously failed, e.g. a `main`
  calling a multi-sig `pick`) carries a view. Was `None`-on-fail.
- **Synthetic bodies populated DIRECTLY at synthesis** (`Span::SYNTHETIC` is
  outside span-keyed transport): ctor `Def`s in the `adt.rs::register_type_def_with_ctor_infos`
  `build_adt_entries` return loop (`ConstrADT` body, empty sidecars); product
  field accessors in `synthesise_one_accessor` — the accessor's single pattern
  arm gets `resolved_ctor` = the owner product ctor's canonical STORAGE key (the
  bare type name), which CLOSES the backend S19 `resolved_ctor: None` fallback.
- Backend `lib.rs:905` region: the `requires_codegen_view` bypass RETIRED (fn +
  its two predicate unit tests deleted); the match reads a present view for ALL
  kinds and returns a precise `CodegenError` on `None`. `lenient_mono_from_expr`
  survives only as the `#[cfg(test)]`-reachable `jit.rs::compile_defn` helper
  (rustdoc corrected — no live caller, KC-W0-2 finding; W3 deletes both).

**Ownership side-channel (the byte-identity subtlety, flagged as a §5 note to
`/arch`).** Populating views pulls entries into the ownership fixpoint universe
(`collect_universe` keyed on "has a view"); the accessor got a `self`-Borrowed
summary → RC-drop elided → CLIF DIVERGED (golden class 02 RED), and the
cluster-fixpoint perturbation cascaded into `main`. Cure: `collect_universe`
now PINS the universe to the pre-flip set — a genuine STRICT-concrete body
(`from_expr` succeeds on the stored `ast`), which the lenient/synthetic classes
fail — so ctor/accessor/lenient-fallback views stay OUT of ownership,
`mode_summary: None`, byte-identical. (The flip changes WHERE the view is built,
not codegen; this keeps that true through the ownership seam too.) NOT a §5
deviation in mechanism — the §5 ruling stands; this is the one non-obvious seam
the byte-identity gate surfaced. Flagged for `/arch` awareness.

**Golden-gate result (byte-identity confirmed per class).**
`cargo nextest run --test golden_clif_w0b` = 5/5 GREEN, byte-identical: 01 ctor
`Def`, 02 synth accessor (the `resolved_ctor` keyed read via `ctor_meta_at`
lowers identically to the old `lookup_constructor` fallback — the DC-11 cure
holds), 03 multi-sig (incl. the lenient `main`), 04 `__expr`, 05 macro-clause.
No re-baseline.

**KC-W0-6 (backend + int fixture-sidecar population).** Added
`test_support::test_codegen_view` (total, threads `resolved_targets`) as the
hand-built-fixture view helper. Fixed the two backend fixtures that hit the new
hard-error (`cache::tests` `answer`, `fn_as_value` ctor `Some`) and the int-side
`worker::tests::mk_def_with_got` (covered 4 int-test regressions — view-less
macro-clause/defn fixtures). `jit.rs::compile_defn` "the REPL calls directly"
rustdoc corrected (every caller `#[cfg(test)]`). Broad per-fixture
`resolved_targets` FQ population is best co-landed WITH W1 (the reads validate
them; a blind unread carrier risks silent mis-dispatch, anti-Principle-24) — the
enabling helper is landed.

**FIXME 0619 legs.** Item 1 (Important — `builtin_storage_fq` kind-gate,
pinned), item 3 (Minor — AutoCurry plain-arm callees edge now via `user_fn_refs`,
not the wrong caller-module), item 4 (Minor — CLAUDE.md `record_user_fn_ref` →
`record_reference_target`) all LANDED. Item 2 (self-recursion carve-out over-
matching a same-named local) DEFERRED to the W1 brief as a locals-check-before-
keyed-read invariant (FIXME 0619 updated to carry only item 2).

**New pins (typecheck `#[cfg(test)]`, all green):**
`resolved_target_builtin_fq_ignores_shadowing_user_fn` (0619 leg 1),
`w0b_synth_accessor_view_carries_resolved_ctor` (§5 obligation 1),
`w0b_every_codegen_reached_entry_carries_a_view` (§5 obligation 2 — the
totalization pin).

**Acceptance.** `golden_clif_w0b` GREEN (byte-identical); backend + typecheck
unit suites GREEN; full `--no-fail-fast` = 13-RED baseline unchanged (the 13 are
the known S110 defect guards — `derive` quasiquote 0613, the `_neg` guards, vec
UAF, etc.); `cargo check --workspace --tests` + clippy clean (no new lints); no
`CACHE_SCHEMA_VERSION` bump (population-extent rides the schema-19 window +
BUILD_ID, per design §8). W3 can now delete `lenient_mono_from_expr` + the
lenient arm (both dead on the live path).

### /dev (W1) — the call seam (2026-07-16, BLOCKED on a producer gap → FIXME 0620)

Flipped the `apply.rs` dispatch funnel from resolution-by-scan to a keyed read of
the `MonoExpr::{Apply,Var}.resolved_target` carrier → the ONE
`CompileContext::entry_at(&FQSymbol)` fetch (the `ctor_meta_at` generalisation:
direct two-level map read, NO chain-follow / NO alias substitution / NO global
scan — Rev-2 §1.3) → discriminate on the fetched entry's `DefKind`. **The core flip
is CORRECT (`golden_clif_w0b` 5/5 GREEN byte-identical), but W1 is BLOCKED by a
BROAD producer gap and did NOT land** (would add ~6 new e2e REDs beyond the ~13
baseline).

**Sites flipped (S1,S2,S5,S6,S7,S8,S9) — each lost its apply-site resolver caller:**
- **S1** `apply.rs` BuiltinFn `is_extern_primitive` GOT-vs-extern — was
  `resolve_got_target(op_name).is_some()`; now `entry_at(apply_target).callable_got_slot().is_some()`.
- **S2** BuiltinFn platform GOT-flip — same `resolve_got_target` → `entry_at` flip.
- **S5** `compile_consuming_arg_list_moded` borrow-elision — was
  `resolve_callee_summary(name)`; now `entry_at(fq).mode_summary()` (the `callee`
  name param retired). `resolve_callee_summary` keeps its W2 caller (S15).
- **S6** `compile_direct_call` poll arm — was `resolve_poll_effect_target`; now the
  `DefKind::PlatformEffect { poll_shape: true }` arm off the ONE fetch.
- **S7** `compile_direct_call` unified GOT dispatch — was `resolve_got_target`; now
  `entry.callable_got_slot()` off the fetch (home == `fq.module`, byte-identical
  (symbol, slot)). `resolve_got_target` keeps its W2 callers (S10/S13).
- **S8** platform fn-name stamp — was `resolve_platform_effect_target`; now the
  `DefKind::PlatformEffect` discriminator off the same fetch (`fq_name = home/fq.symbol`).
- **S9** `PrimitiveExtern` ABI key — was `resolve_extern_target`; now the
  `DefKind::PrimitiveExtern` arm (`fq.symbol` IS the ABI key).
- **Locals-before-keyed-read (0619 item 2, §1.1 pinned invariant):** `compile_var_apply`
  checks `variables.contains_key(name)` FIRST (moved above the ctor/keyed arms) so
  a shadowing local (the producer's self-recursion carve-out over-matches it) is
  never mis-dispatched to the carrier's FQ. Commented as the pinned invariant.
- `resolve_platform_effect_target` / `resolve_poll_effect_target` /
  `resolve_extern_target` lost their SOLE (apply-site) callers → `#[allow(dead_code)]`
  + W3-delete note (kept for their `resolution/tests.rs` unit callers; deleted in
  W3 §3 S23). `data_constructor_info` deleted (dead after S3). `entry_at` added to
  `CompileContext` (context.rs) as the §1.3 reader.

**BLOCKER — S3/S4 (ctor `Apply`) + all member-aliased references, FIXME 0620 →
/arch.** The §1.1 carrier for a sum ctor / field accessor MUST be the canonical
`member_key` terminal (`IO.Pure`, `Box.v`), but the producer records the bare
**alias** (`Pure`, `v`) — `cranelisp_types::resolve::Resolved.fq` (resolve.rs:458/687)
composes `symbol: canonical_symbol(WRITTEN_NAME)`, not the terminal storage key
where `Resolved.entry` lives. `entry_at` (direct read) lands on the `Import` alias
and misses (`undefined function: v`/`Pure`). BROAD: every bare sum-ctor construction
+ every field-accessor call, same-module and imported. Dispatch-leg Apply carriers
(trait/sig-dispatch/auto-curry) are UNAFFECTED (they record the mangled key
directly). The W0.1b sweep table mis-attributed the ctor recorder to `instantiate_ctor`;
the actual recorder is `record_reference_target` → `scope_resolve`, which emits the
alias. **Fix is cross-crate (cranelisp-types resolve.rs OR typecheck
record_reference_target) — out of the backend-narrow boundary → flagged to /arch
(FIXME 0620), NOT improvised (Rev-2 forbids a backend chain-follow).** S3/S4 are
therefore kept on the UNTOUCHED legacy `lookup_constructor` resolver (Rev-2 §1.2
option b, "the wave has not arrived" — NOT a hybrid; the ctor kind is simply not
flipped) so ctors still compile; only the member-aliased accessor calls (UserFn
kind, keyed path) red the e2e suite.

**KC-W0-6 (backend fixture sidecars):** NOT done — ~23 backend unit fixtures
(`poll_codegen`/`par_codegen`/`dispatch`/`extern_call`/`module_assembly`/`launch`
tests) hand-build empty `resolved_targets` and now hard-miss the keyed read;
populating them is co-land-with-W1 work, deferred until the producer gap unblocks
a landable W1 (populating fixtures that can't ship is premature).

**Tree state / next.** The W1 backend implementation is complete, builds clean
(`cargo check`/`--tests`/clippy zero warnings), and is `golden_clif_w0b` 5/5
byte-identical — but is left UNCOMMITTED (stashed after committing this note +
FIXME 0620) because it reds the suite pending the producer fix. Sequence to land:
(1) /arch rules FIXME 0620 (canonical terminal-key carrier for member-aliased
refs); (2) a typecheck-or-types /dev change-set lands it (+ per-leg unit pins);
(3) re-deploy /dev (backend) → pop the W1 stash, flip S3/S4 to the keyed
`ctor_meta_at` read, populate the KC-W0-6 fixture sidecars, verify golden +
13-RED-baseline-unchanged, commit.

### /arch (0620 ruling + producer re-sweep) — RULED; types half LANDED (2026-07-16)

**Ruling (`backend-keyed-consumer.md` §1.1.2, FIXME 0620 deleted).** Neither
filed candidate as filed: candidate 1 (repoint `Resolved.fq`) rejected — `fq`
is the display/attribution/`callees` reference identity under the S20/S21
byte-identity pins; candidate 2 as filed ("derive off `Resolved.entry`'s
storage key") is not implementable — a `ModuleEntry` does not carry its own
table key (an accessor is a plain `UserFn` `Def`), and the class is BROADER
than member keys: **renamed imports/re-exports `[(foo bar)]` (grammar §2)
hit the identical gap**, unrecoverable from any terminal entry. The uniform
fix: **the walk surfaces the terminal storage key** — `Resolved` gains
`storage_key` + `storage_fq()` (threaded through both chain-follow walks; the
only actor that knows the key) — and the recorder records THAT.
`Resolved.fq` untouched → display byte-identical by construction.

**Landed by /arch (types half, behaviour-invariant):** `Resolved.storage_key`
+ `storage_fq()` + `#[non_exhaustive]`; `chain_follow_committed`/
`chain_follow_to_home` thread the key (`resolve_terminal_entry_home_and_key`
pub(crate) sibling; the public fn is now its projection); 5 unit pins
(`resolve/tests.rs::storage_key_*`: member alias, renamed import, qualified
renaming re-export, prelude-fallback alias, unaliased identity); types
`public-api.txt` +2 additive; `interfaces.md` two-identities narrative; types
CLAUDE.md trap entry. Workspace compiles untouched; types suite 199/199.

**→ /dev (typecheck) ACTION — the ~3-line recorder flip + pins (unblocks W1):**
1. `checker.rs::record_reference_target` — the `resolved_targets` insert
   (checker.rs:1429) takes `resolved.storage_fq()` instead of
   `resolved.fq.clone()`. `user_fn_refs` (the `callees` feed) STAYS on
   `resolved.fq` — persisted-value stability; residual filed as FIXME 0621.
2. `callees.rs::builtin_storage_fq` — the `def_resolved` arm returns the
   resolution's `storage_fq()` (same value today; structural uniformity).
3. Unit pins per §1.1.2: member-aliased ctor carrier == `member_key`
   (`Pure` → `IO.Pure`); member-aliased accessor carrier == `member_key`
   (`v` → `Box.v`); renamed-import carrier == source storage key.
4. NO `CACHE_SCHEMA_VERSION` bump (value-only conformance repair inside the
   schema-19 window; carrier unread until W1; `BUILD_ID` covers dev-cache
   skew).

**Re-sweep verdict (the class close).** §1.1.2's recorder-grounded 19-row
table traces the ACTUAL recorder for every reference kind (the §1.1.1 sweep
had mis-attributed the ctor recorder to `instantiate_ctor`; the bare-spelling
recorder is `record_reference_target`) and verifies recorded SYMBOL ==
terminal storage key. After the /dev flip: **NO remaining producer gap for
any W1 OR W2 kind** — rows 1–19 all storage-key-correct; the rename surface
of the language is exactly the `Import`-edge `source.symbol`, which the walk
now threads across every edge. §1.1's new carrier value-source rule
(walk-resolved `storage_fq()` / mint-resolved probe-or-registration key /
transport — NEVER a written spelling) is the structural close; `/review`
rejects violations on sight. **W1 re-deploy (pop `stash@{0}`, flip S3/S4 to
keyed `ctor_meta_at`, populate KC-W0-6 fixtures) is GO once the /dev flip
lands — no further producer prerequisites, W2 producer work also nil.**

### /dev (W1 re-deploy) — LANDED (2026-07-16)

Coordinated typecheck-recorder-flip + backend-W1 re-deploy, one change-set.

**Step 1 — recorder flip (typecheck, value-only, no schema bump).**
- `checker.rs::record_reference_target`: the `resolved_targets` insert now takes
  `resolved.storage_fq()` (was `resolved.fq.clone()`) — records the TERMINAL
  storage key, not the written alias (§1.1.2). `user_fn_refs`/`callees` UNCHANGED
  on `.fq` (FIXME 0621). Carrier rustdoc updated to the two-identities model.
- `program/callees.rs::builtin_storage_fq`: the `def_resolved` arm maps
  `r.storage_fq()` (was `r.fq`) — same value today, flipped for uniformity.
- 3 unit pins (`program/tests.rs`): member-aliased bare ctor carrier ==
  `member_key(Maybe, Some)`; member-aliased bare accessor carrier ==
  `member_key(Box, v)`; renamed-import `[lib [foo as bar]]` carrier == source
  storage key `lib/foo`. Typecheck lib suite 693/693.

**Step 2 — backend W1 re-deploy.**
- `git stash pop stash@{0}` — clean (backend-only, disjoint from the typecheck
  flip); the S1–S9 `apply.rs` flips + `entry_at` + locals-before-keyed-read
  invariant landed intact.
- **S3/S4 ctor `Apply` flipped** (`apply.rs::compile_var_apply`): the legacy
  `lookup_constructor` chain-follow → keyed `ctor_meta_at` read off the callee
  Var's carrier (now the canonical `member_key`). Callee carrier computed ONCE,
  reused by the ctor branch + the S5/S7 direct-call arm. This removes the last
  apply-site caller of `lookup_constructor`; the fn stays (live W2/W3 callers in
  `literals.rs`/`fn_as_value.rs`/`match_codegen.rs` S11/S16/S19/S20) for the §3
  W3 deletion — no `#[allow(dead_code)]` needed (not yet dead).
- **KC-W0-6 fixture population (24 backend unit fixtures)**: the harness now
  threads the dispatch carriers it computes from the tables it builds —
  `TestCheckResult.resolved_targets` + `make_def_entry_slot_with_targets`/
  `make_def_entry_with_targets` (compile_to_module fixtures: dispatch/extern/
  match/module_assembly), `jit::compile_defn_with_targets` +
  `lenient_mono_from_expr(expr, resolved_targets)` (CLIF-probe fixtures: poll/
  par/launch), plus shared `call_carriers`/`insert_user_fn_stub` helpers (a
  NotDetermined stub makes `entry_at` resolve to the byte-identical FuncId tail).
  `extern_..._without_resolved_call_fails` assertion updated to the Rev-2
  carrier-miss error (replaces the old "undefined function" surface).

**Acceptance — ALL GREEN.** `golden_clif_w0b` 5/5 byte-identical (mechanism
change, not codegen); backend unit 411/411; typecheck unit 693/693; the 5 named
accessor/ctor e2e classes GREEN + `applied_annotation_bare_var_pins_through_ctor`
GREEN; full suite **exactly 13 RED** — unchanged known-defect guards (3×
generic_value §3.11, ownership_reuse, 2× spec_03 §3.11, 2× spec_05, 2× spec_07,
2× vec_assoc UAF [W2 fix], stdlib_conformance = SG-1 `derive`/0613). ZERO
W1-signature reds (no carrier-miss/entry-miss anywhere in the suite) → no
W1-introduced regressions. No public-API/schema/cache change (backend-internal +
value-only typecheck flip). `cargo check --workspace --tests` clean; no new
clippy lints in touched files.

### /dev (W2) — value seam + 0585 backstop + vec-assoc UAF (2026-07-16, LANDED with a scoped carry)

Backend-narrow. Three deliverables; two clean, the third (0585) surfaced a
cross-crate scope finding (below). **Baseline 13 → 11** (VA-1/VA-2 flipped;
VP-3/4/5 carry — see finding). `golden_clif_w0b` 5/5 byte-identical.

**1. Value-seam flip (S10–S18) — the carrier read replaces the value-site
resolvers.** `MonoExpr::Var.resolved_target` is threaded from the `compile_expr`
dispatch (`fn_compiler.rs`) into `compile_var`, and on into `compile_fn_as_value`
→ `compile_fn_wrapper_body` → `emit_wrapper_call`, plus `emit_curry_target_call`
and `compile_auto_curry`/`_wrapper` (auto-curry threads the Apply carrier;
`apply.rs` AutoCurry arm passes `apply_target`). Six new keyed-read helpers on
`CompileContext` (`context.rs`): `is_callable_target_at` (S12), `arity_at` (S14),
`callee_summary_at` (S15), `is_inline_primitive_at` (S17/S18), `got_entry_at`
(S10), `is_slotless_template_at` (0585). Per-site:
- S11 nullary-ctor fold → `nullary_constructor_tag(carrier)` → `ctor_meta_at`.
- S12 fn-as-value gate → `is_known_function(name, carrier)` (`func_ids` fast-path
  ∨ `is_callable_target_at`).
- S13 operator-as-value → direct `got_entry_at({primitives, <mapped>})` (§1.4
  synthesized name, no carrier/resolver).
- S14 arity → `arity_at`. S15 summary → `callee_summary_at`. S16 ctor-as-value →
  `ctor_meta_at`. S17 vec-query → `is_inline_primitive_at(carrier)`. S10
  GOT-entry → `got_entry_at(carrier)` + hard-miss (Rev-2, no scan fallback).
- S18 (BuiltinFn curry leg) → `is_inline_primitive_at({primitives, jit_name})`;
  the TraitMethod arm keys `emit_wrapper_call` off `{impl_module, mangled}` (the
  W0.1b resolution product).

**Resolvers that lost their value-site callers (for W3 deletion, §3 S23):**
`resolve_is_callable_target`, `resolve_func_arity`, `resolve_vec_query_primitive`,
`resolve_callee_summary` (each now caller-less), and `resolve_got_target` /
`resolve_got_entry` (only the dead-but-present `resolve_got_entry` references
`resolve_got_target` now). All marked `#[allow(dead_code)]` with a §3-S23 note;
the four caller-less ones dropped from the `compiler/mod.rs` re-export (kept only
`resolve_got_target` for the dead `resolve_got_entry`). `lookup_constructor`
retains its S19/S20 callers (both W3), so it is NOT yet dead. **W3 grep-gate
delta:** after W3 deletes S19–S23, the gate goes green — the value seam already
holds zero live resolver reach. Fixture top-up: `test_support.rs` populates the
value-position vec-query Var carrier (`collect_vec_query_value_carriers` →
`make_def_entry_slot_with_targets`) so the 3 `vec_*_as_value` unit fixtures key
correctly. Backend unit 416/416.

**2. The 0585 loud backstop (design §7 leg 2) — LANDED, but see the finding.**
`literals.rs::compile_var`: a value-position `Var` whose carrier fetches a
slot-less `Polymorphic`/`Constrained` template now hard-`CodegenError`s with the
§7 wording ("generic value reference '<name>' reached codegen without a mono
instance"), release builds included, REPLACING the misleading `undefined
variable: gcount` leak at `literals.rs:191`. Confirmed firing on the die case.

> **CROSS-CRATE FINDING (VP-3/4/5 need typecheck, not backend).** The three §B
> die-leg negatives (`generic_value_{in_if_branch,in_match_arm,as_vec_element}_
> indeterminate_neg`) assert the output **contains `"ambiguous"` and does NOT
> contain `"codegen error"`** — and their `// defect:` locus is
> `crates/cranelisp-typecheck §3.11 finalization gate ... owner=/dev`. Every
> backend `CranelispError::CodegenError` displays as `"codegen error at …:"`, so
> **no backend error — including this honest §7 backstop — can satisfy the
> assertion.** The die case (`(if c gcount gother)` at top level, a polymorphic
> value with no concrete use) must die CHECK-SIDE with the §3.11.1 ambiguity
> BEFORE codegen. typecheck's `find_ambiguous_value_position`
> (`program/finalize.rs`) already scans if/match/vec positions but is skipped for
> a top-level POLYMORPHIC expression (the known unlanded gap: typecheck
> CLAUDE.md "the §3.11 ambiguity gate … Not yet landed … reported to /sprint as a
> coordinated seam"). **These three are a typecheck §3.11 finalization fix, out
> of backend narrow-deployment.** They stay RED as failing-not-ignored repros
> (their own record+trigger — no redundant FIXME per the "no FIXME with a failing
> test" rule). The dispatch's "backend backstop flips them green / 13 → 8" is
> therefore not achievable backend-only; the honest outcome is **13 → 11**, and
> the 0585 CLASS closes when the typecheck §3.11 leg lands alongside this
> backstop. Recommend `/sprint` schedule a typecheck `/dev` deployment for the
> §3.11.1 top-level-polymorphic-value gate.

**3. vec-assoc UAF ×2 (VA-1/VA-2) — ROOT-CAUSED + FIXED, behaviorally verified.**
- **Root cause (RC-trace + CLIF evidenced).** `(defn assoc [v i x] (vec-set v i
  x))`: the COW in-place arm (rc==1) returns the SAME Vec pointer, so `v`'s
  reference transfers into the returned Vec — but `v` is a heap param that
  `pop_scope_with_cleanup` `rc_dec`s at scope exit (block4 in the CLIF decs `v3`
  unconditionally), freeing the just-returned Vec. RC trace: one `alloc rc=1` →
  premature `free rc=0 len=3` BEFORE the caller's `vec-get` reads it → garbage /
  `--link` SIGABRT. The identity fn `(idv [v] v)` is safe only because a bare-Var
  return is a recognized move (`return_var_in_scope`); a COW-computed return that
  ALIASES the param was not.
- **Fix at the RC-emission seam** (not a symptom move). New free fn
  `return_cow_source_in_scope` (`fn_compiler.rs`) recognizes a body that is
  directly `(vec-set v …)`/`(vec-push v …)` with `v` a scope-frame binding →
  records `FnCompiler::return_cow_source`. Two coordinated effects: (a) `v` folds
  into `skip_var` so its scope-exit dec is suppressed (`protect_return_value`
  no-ops when `skip_var` is set — no spurious inc); (b) `compile_vec_set`/
  `compile_vec_push` (`vec_codegen.rs::cow_source_ownership`) flip the COW **copy**
  branch from `Borrowed` to `Owned` so the copy path (which returns a FRESH Vec,
  leaving `v` unreferenced) releases `v` itself — scope cleanup no longer does.
  Both arms then decrement `v` exactly once: in-place transfers, copy releases.
  Byte-identical when the pattern is absent (`Borrowed`, no emission) — hence
  `golden_clif_w0b` unchanged.
- **Behavioral verification (per the "verify fix, not symptom" rule).** exit=99
  under `--run`; VA-1 (REPL, full value) + VA-2 (`--link`, exit 99, no SIGABRT)
  GREEN; **10× `--run` deterministic 99**; RC trace balanced (one alloc, one free
  — the free now lands AFTER the `vec-get` read). Copy-branch exercised with a
  SHARED source (`w` used by both `assoc` and a later `vec-get w`) → `w` COPIED
  (unmutated, `b=6`), result 105, clean exit, no leak/double-free — the `Owned`
  copy branch verified. `vec-push` param-return variant → 30. **VA-4**
  (`vec_cow_value_use_leak`, the leak-inversion fence, all 3) stays GREEN — no
  over-correction into a leak.
- **VA-3 unit pin** (`return_cow_source_tests`, 5 tests): vec-set/vec-push on a
  returned scope param ⇒ `Some(v)`; identity bare-Var return, non-frame source,
  and `vec-get` (non-mutating) ⇒ `None`. Pins the ownership DECISION at the seam.

**Release gate:** `cargo check -p cranelisp-backend` (lib + `--tests`) zero-warning;
`clippy --all-targets` no new lints in touched files; no public-API/schema/cache
change (CACHE_SCHEMA_VERSION stays 19, backend-internal). Full suite 11 RED (the
13 W1 baseline − VA-1/VA-2); every RED traces to a known open defect (VP-3/4/5
typecheck §3.11, R16/R17 ×2, 0590 ×2, spec_05 ×2, ownership_reuse, SG-1 derive).

### /review (W2) — value seam + 0585 + vec-assoc (2026-07-16, `369c226c`)

**Gating verdict: W2 is CLEAN to build W3's deletions on.** The value seam holds
zero live resolver reach (census grep-verified); Rev-2 held (hard `CodegenError`
on S10 carrier/entry miss, §1.2 wording; the only fallbacks are the local
per-unit `func_ids`/`func_arities` maps, which the design blesses — not
resolvers); S13/S18 use the §1.4 synthesized `{primitives, <name>}` direct read;
all six `context.rs` helpers are thin kind-arm projections off `entry_at`;
operator-as-value probed working under TestStandard. Dead-marking census is
ACCURATE: the four caller-less resolvers have only `resolution/tests.rs` unit
callers; `resolve_got_target`'s sole non-test caller is the dead
`resolve_got_entry` (apply.rs:1777); `lookup_constructor` retains exactly its
S19 (match_codegen.rs:263) + S20 (:600) callers — the W3 grep-gate delta is
correctly scoped. No public-surface movement (all `pub(crate)`). No `unsafe`
touched. 0585 backstop fires with the exact §7 wording (probed:
`(if (lt-i64 0 1) gcount gother)` → "generic value reference 'gcount' reached
codegen without a mono instance"), plain release-reachable error, correctly
ordered after the local-`variables` and `is_known_function` gates. **The `/dev`
VP-3/4/5 finding is CONFIRMED correct**: the die-leg negatives
(`tests/generic_value_use_mono.rs`) assert `contains("ambiguous")` AND NOT
`contains("codegen error")` — structurally unsatisfiable by any backend
`CodegenError`; they need the typecheck §3.11.1 gate; not a W2 defect.

**Finding R-W2-1 (Important — the headline): the vec-assoc RC fix is NARROW;
the UAF class stays open on sibling shapes (probed at `369c226c`,
deterministic, both faces).** The fix covers only the direct-body shape. Two
2-line siblings still fail:

- `(defn f [v i x] (let [r (vec-set v i x)] r))` +
  `(vec-get (f [1 2 3] 1 99) 1)` → REPL garbage i64 (0/3 correct; RC trace:
  alloc → premature free BEFORE the read); `--link` with
  `(defn main [] (Pure …))` deterministically ABORTS ("corrupted double-linked
  list", exit 134) — the exact VA-1/VA-2 signature.
- `(defn m [v i x] (match i [_ (vec-set v i x)]))` → REPL garbage.

**Mechanism (evidenced, not conjectured): both siblings go GREEN under
`CRANELISP_NO_OWNERSHIP=1`.** The kill path is the B3.2 return-protect elision:
the enclosing fn's ownership summary computes `result == Fresh` — typecheck
`ownership/transfer.rs:590` defaults a summary-less callee's result to
`ResultMode::Fresh`, and the COW primitives carry no summary — so
`return_is_fresh_by_summary` elides `protect_return_value`,
`pop_scope_with_cleanup` decs `v`, and the COW in-place arm's returned ALIAS is
freed. A `Fresh` result claim for a COW op is FALSE on the rc==1 in-place arm
(dynamically Fresh-or-AliasOf(0)); the `unwrap_or(Fresh)` default is the
UNSOUND direction for the elision consumer — it contradicts the spine's
absence-⇒-conservative rule (`ownership-inference.md` monotone soundness) and
falsifies the B3.2 rustdoc claim (fn_compiler.rs: "`result == Fresh` is
therefore now sound for *any* body shape"). The W2 recognizer compensates at
exactly ONE body shape — a second, narrower codepath deciding what the summary
already claims (the divergent-duplication smell). Probed SAFE for the record:
direct body (fixed), if-branch (one or both COW arms), chained
`(vec-push (vec-push v 4) 5)`, let-bound local source, lambda-captured source,
COW result re-consumed in-body, shared-source copy branch (101, RC balanced —
no Owned-flip leak; VA-4 verified independently), nested double-COW aliasing
corners (correct; the `is_last_use` gate confines the flip to one site).
**Routing:** (a) `/testing` commits the two sibling repros failing-not-ignored
(REPL + `--link` faces; record+trigger, no FIXME per the failing-test rule);
(b) the class fix is typecheck-side (COW primitive result facts / the
transfer.rs:590 Fresh default) — cross-crate, out of backend narrow scope,
needs `/sprint` to schedule with `/arch`/`/qa` attribution; the B3.2 rustdoc
claim corrects in the fixing change-set; (c) `/qa`: the vec-assoc matrix
covered VA-1..4 but no body-shape variant axis (direct/let/if/match ×
{in-place, shared}) — the definition-variant coverage lens applies. Not a W2
regression (pre-existing; W2 fixed a real subset and its own claims all held) —
hence Important, not Blocker; must be scheduled in-sprint, not carried by habit.

**Finding R-W2-2 (Minor, `/dev`): `return_cow_source_in_scope` rustdoc
overclaims its guard.** "Restricting to the direct body guarantees `v` is used
exactly once" and "the element argument aliasing `v` … does NOT match" are
false of the function as written — `(vec-set v (vec-get (vec-set v 0 1) 0) x)`
matches, with `v` used twice (the recognizer never scans `args[1..]`). The
operative safety condition lives elsewhere: `cow_source_ownership` only flips
inside the `is_last_use` COW arm, so the flip lands at exactly one site and the
suppressed scope dec is balanced by exactly one release (probed correct in the
aliasing corners). Correct the rustdoc to name the real invariant (or add the
scan it claims) — an RC seam documenting a guard it doesn't enforce is a
maintenance hazard.

Minor observation (no action owed): stale `lib.rs` rustdoc still narrates
resolver-based arity/GOT resolution (lines 37/106/556/842/1463 area) — already
scheduled for W3 by design §4.

### /dev (W3) — the deletion wave (2026-07-16, BLOCKED on a producer gap → FIXME 0622)

Backend-narrow. The W3 deletions were IMPLEMENTED in full and GREEN in isolation,
but landing them exposes a **cross-module-mono `pattern_ctors` producer gap** in
typecheck that the §1.1.2 completeness re-sweep missed. Per Rev-2 (§1.2, no
keyed-read-else-resolver hybrid) and the dispatch ("a match-position hard-miss is
a producer gap to flag to /arch, NOT a workaround"), **W3 cannot delete the S19
fallback until the producer gap closes** — mirroring W1 → BLOCKED on 0620 → W1.1b
→ re-deploy. Work preserved in `git stash@{0}` ("S110 W3 backend deletion …");
tree restored to the clean W2 green baseline.

**What was implemented (all green in the stash):**
- **S19 (`match_codegen.rs:263`)** — deleted the `None`-arm `lookup_constructor`
  fallback; a `None` `resolved_ctor` on any ctor pattern is now a hard
  `CodegenError` (Principle 18; the §5 W0.b totalization claim).
- **S20 (`match_codegen.rs:600`)** — folded `resolve_field_types` onto
  `ctor_meta_at(resolved_ctor)` (renamed `concrete_field_types`); the arm's carried
  storage identity replaces the redundant `lookup_constructor` re-resolution.
  Threaded `fq` through `compile_constructor_pattern` → `compile_data_pattern`.
- **Deleted the resolver family (§3 S21–S23):** `resolve_driven` + `resolve_chain`
  + the `symbol_tables.iter()` global scan + all ten entry points
  (`resolve_got_target`, `resolve_is_callable_target`, `resolve_vec_query_primitive`,
  `resolve_callee_summary`, `resolve_platform_effect_target`,
  `resolve_poll_effect_target`, `resolve_extern_target`, `resolve_func_arity`,
  `lookup_constructor` in `context.rs`, `resolve_got_entry` in `apply.rs`).
  `resolution.rs` shrinks to the two naming primitives (`got_data_symbol_name`,
  `inner_fn_discriminator_for`). Deleted the 8 resolver unit tests in
  `resolution/tests.rs` (kept the 2 naming-primitive tests). Deleted the backend
  `lenient_mono_from_expr` wrapper (`lib.rs`); its test-only caller
  (`jit::compile_defn`) now calls `cranelisp_types::MonoExpr::lenient_from_expr`
  directly. Dropped `resolve_got_target` from the `compiler/mod.rs` re-export.
- **Grep gate (would be) GREEN:** `resolve_driven|resolve_*_target|lookup_constructor|
  lenient_mono_from_expr` → zero LIVE occurrences in `crates/cranelisp-backend/src/`
  (only rustdoc/comment mentions remain; the `vec_codegen::resolve_elem_*_fn_ptr`
  drop-glue helpers and `match_codegen::resolve_field_types`→`concrete_field_types`
  are not name resolvers). Backend rustdoc updated (`lib.rs //!` lines 37/84/106/556-area,
  `compiler/mod.rs`, `context.rs` `module_aliases` field, `cranelisp-backend/CLAUDE.md`
  seam map). `module_aliases` is now threaded-but-unread — its removal from
  `compile_to_module`/`build_compile_context` moves the `pub` surface, so deferred
  out of W3 (noted in the field rustdoc).
- **Backend unit suite 408/408 GREEN** in the stash (416 − 8 deleted resolver
  tests). Threaded a `pattern_ctors` sidecar into the test harness (`test_support.rs`
  `TestCheckResult`/`make_def_entry_inner`) — the KC-W0-6 discipline — and populated
  it in `test_compile_match_with_fields`. `golden_clif_w0b` 5/5 byte-identical.

**The blocking gap (FIXME 0622, `target: /arch`).** A generic ctor-pattern body
(`is-ok?`/`unwrap-or` in `fn.result`) monomorphised by a cross-module call (from
`fn.result.test` via `[super […]]`) yields a mono instance whose
`MonoMatchArm.resolved_ctor` is `None`: the mono view is built at
`monomorphise.rs:519` with the CALLER's `pattern_ctors`, but the template's Ok/Err
pattern spans were recorded in the DEFINING module's separate check run. The
`monomorphise.rs:516-518` comment states the false assumption ("the original
template check's entries serve every instance"). Masked on W1/W2 by the S19
fallback; W3's deletion surfaces it as a hard miss that fails `fn.result.test`
codegen → cascades to `unknown type Result` → ~53 `spec_11_stdlib` /
`stdlib_conformance` REDs. Same-module mono and direct user matches are correct
(verified). The fix is typecheck-side (transport / union the defining module's
template `pattern_ctors` into the cross-module mono view — the pattern-ctor analog
of W0.1b's storage-module derivation), out of backend narrow scope.

**Recommendation:** `/arch` rules the transport mechanism (FIXME 0622); `/sprint`
schedules a typecheck `/dev` fix + a `/testing` cross-module-mono pattern-ctor
repro (failing-not-ignored); then re-dispatch W3 `/dev` (backend) to pop
`stash@{0}` and complete the grep-gate deletion. Full suite currently at the
clean W2 11-RED baseline (unchanged; W3 landed nothing).

**Note for `/audit`:** the resolution seam is NOT yet grep-zero — W3 is blocked on
FIXME 0622. The backend end-state (zero live `resolve_*`) is implemented and
staged in `stash@{0}`, pending the producer fix.

### /arch (0622 ruling + exhaustive producer sweep) (2026-07-16)

**FIXME 0622 RULED + deleted** — `design/arch/backend-keyed-consumer.md`
**§1.1.3** is the binding record. Headline findings:

1. **The gap class is CHECK-RUN provenance, broader than filed.** The mono view
   at `monomorphise.rs:519` reads the ENCLOSING run's `pattern_ctors` while the
   body was annotated by the per-instance recheck. That misses cross-module
   (the filed repro) AND cross-check-run same-module (REPL-incremental:
   template defined in input 1, first concrete call in input 2) — the latter
   kills the FIXME's union candidate outright (the defining run's map no
   longer exists at mint time).
2. **The transport mechanism already exists — no new machinery.**
   `recheck_body_for_mono` re-checks the full body with the fresh per-instance
   map live and `current_module` switched to `home`; `check_constructor_pattern`
   → `instantiate_ctor` re-records every ctor-pattern span into the
   per-instance map, defining-module-correct, and the auto-curry drain runs
   inside the swap window. The per-instance map is already complete for all
   three carriers; P7 just reads two different maps.
3. **One sibling cell found by the exhaustive sweep:**
   `register_test_fn_mono_roots` (`register.rs:931`) — same structure (view
   from enclosing maps, body from per-root recheck); correct-by-reach same-run,
   gapped on the cross-run retry edge.
4. **Why this is the LAST producer axis:** a span-keyed sidecar has exactly
   three axes — key values (closed 0616), carrier values (closed §1.1/§1.1.2),
   map instance (closed §1.1.3). The §1.1.3 matrix dispositions every cell of
   3 carriers (grep-closed: `resolved_target`×2 + `resolved_ctor`) × 9
   view-construction paths (grep-closed `from_expr`/`lenient_from_expr`
   callers).

**`/dev` action (typecheck-narrow, ONE change-set, pinned §1.1.3):**
`finalize_mono_codegen_view` takes the per-instance `resolutions` and builds
the view from ITS two sidecars (delete the `:516–518` false-assumption
comment; state the pairing rule); `register_test_fn_mono_roots` builds from
its per-root recheck maps; `sweep_post_pass_outputs` extends all THREE
`MethodResolutions` fields (drops `pattern_ctors` today — harmless but
partial). NO `cranelisp-types` edit, NO public-API movement, **NO
`CACHE_SCHEMA_VERSION` bump** (value-only conformance repair inside the
schema-19 window, 0472/0620 precedent; `BUILD_ID` covers dev-cache skew).
Unit pins failing-first per §1.1.3 item 4: cross-module mono ctor-pattern
carrier (RED on main), cross-run same-module twin (RED on main), same-run
regression pin. **The unit pins ARE the failing-not-ignored defect record —
do NOT also schedule a `/testing` e2e repro** (an e2e cannot fail on main
while the S19 fallback stands; the ~53 stdlib REDs on the stash are the W3
re-deploy's wave-level acceptance).

**W3 re-deploy verdict: after the `/dev` change-set lands with its pins, the
producer is COMPLETE across all carriers × construction paths — W3 pops
`stash@{0}` (do not touch it until then), deletes S19/S20 + the resolver
family, and runs the §3 grep gate with NO further producer prerequisites.
This is the last producer touch of the 0583 initiative.**

### /dev (W3 re-deploy) — 0622 producer fix + W3 backend deletion (2026-07-16, LANDED)

Coordinated typecheck (0622 map-provenance fix) + backend (staged W3
deletion) re-deploy per the `/arch` §1.1.3 ruling. Two commits on `main`.

**Step 1 — the 0622 map-instance fix (`4c899dd9`, typecheck-only, no
`cranelisp-types` diff, no schema bump).** Three edits, all "read the right
map" per the check-run pairing rule:
1. `traits/monomorphise.rs::finalize_mono_codegen_view` — signature takes the
   per-instance `resolutions: &MethodResolutions` (was `resolved_targets:
   &HashMap`); the view is now built as `MonoExpr::from_expr(body,
   &resolutions.pattern_ctors, &resolutions.resolved_targets)` — BOTH sidecars
   off the one per-instance map. The `:516–518` false-assumption comment is
   deleted and the pairing rule stated in its place. P7 caller passes
   `&resolutions`.
2. `program/register.rs::register_test_fn_mono_roots` — the sibling cell:
   `build_concrete_codegen_view(..)` now takes `&resolutions.pattern_ctors,
   &resolutions.resolved_targets)` (the per-root recheck maps), not
   `state.method_resolutions.*` (closes the cross-run retry edge).
3. `program/finalize.rs::sweep_post_pass_outputs` — added
   `accumulator.pattern_ctors.extend(taken.pattern_ctors)` so the sweep of the
   3-field `MethodResolutions` is total (was dropping `pattern_ctors`;
   behaviour-invariant today).

**The 2 (+1) unit pins** (`program/tests.rs`, spec: §1.1.3): a
`collect_resolved_ctors` walker + a `mono_match_arm_ctor` finder, then —
(i) `mono_ctor_pattern_view_cross_module_carries_resolved_ctor` (RED on main:
arm `None`; GREEN after: `lib/Box`), (ii)
`mono_ctor_pattern_view_cross_run_same_module_carries_resolved_ctor` (the
REPL-incremental twin — template checked in run 1, first concrete call in run 2;
RED on main; GREEN after: `test/Box`), (iii)
`mono_ctor_pattern_view_same_run_carries_resolved_ctor` (regression guard —
GREEN on main too). RED-on-main verified by reverting the one-line
`finalize_mono_codegen_view` fix: pins (i)/(ii) fail with `left: None`, (iii)
passes — then the fix restored. These pins ARE the failing-not-ignored 0622
record (no `/testing` e2e — an e2e cannot fail on main while S19 stands).
Typecheck unit suite 696→699 tests, all GREEN.

**Step 2 — pop the staged W3 backend deletion (`be06f6cb`).** `git stash pop`
of `stash@{0}` applied CLEANLY (backend-only, 13 files, disjoint from the
typecheck fix; stash auto-dropped on success). The deletion (net **-993 LOC**,
209 ins / 1202 del): `resolve_driven` + `resolve_chain` + the arbitrary-order
`symbol_tables.iter()` global scan; the ten resolver entry points
(`resolve_got_target`, `resolve_is_callable_target`,
`resolve_vec_query_primitive`, `resolve_callee_summary`,
`resolve_platform_effect_target`, `resolve_poll_effect_target`,
`resolve_extern_target`, `resolve_func_arity`, `lookup_constructor`,
`resolve_got_entry`); the S19 None-arm fallback + S20 folded onto
`ctor_meta_at(arm.resolved_ctor)`; the backend `lenient_mono_from_expr` wrapper
+ the `lib.rs:909` lenient rebuild arm; the 8 dead resolver unit tests + the
`mod.rs` re-export trim.

**Acceptance — all met:**
- **Grep gate GREEN (the zero-resolver structural proof).** The acceptance
  grep `resolve_driven|fn resolve_.*_target|fn lookup_constructor|lenient_mono_from_expr`
  and the full W3 gate both return ZERO live-code matches in
  `crates/cranelisp-backend/src/` — every remaining occurrence is rustdoc /
  comment. `resolution.rs` retains exactly `got_data_symbol_name` +
  `inner_fn_discriminator_for`.
- `golden_clif_w0b` **5/5 GREEN byte-identical**.
- Backend unit suite **408/408 GREEN**; typecheck unit suite **699/699 GREEN**.
- Full suite back to the **11-RED baseline** (VP-3/4/5 ×3
  [`generic_value_use_mono` if/match/vec], R16/R17 ×2 [`spec_03_types`
  value-position-constraint + unresolved-return-type-dispatch], 0590 ×2
  [`spec_07_traits` hkt-sig + bare-user-type-sig], spec_05 ×2 [ctor-trailing-form
  + multi-arity-no-main], `ownership_reuse` chaining-toggle-off, SG-1 `derive`
  quasiquote). W3 restored 11, added none — the ~53 stdlib cross-module-mono
  hard-miss REDs the staged deletion caused are all GREEN (stdlib conformance
  now fails ONLY on `derive`, the pre-existing SG-1 quasiquote defect).
- `cargo check --workspace --tests` clean; clippy clean at all edit sites (the
  only warnings are the pre-existing project-wide `result_large_err` +
  doc-list baseline). No public-API/schema/cache impact (typecheck value-only,
  backend deletion).

**For `/audit`:** the resolution seam is now grep-zero — the backend performs
ZERO name resolution; the 0583 backend half is complete and the four-axis
producer space (key / value-source / storage-key / map-provenance) is closed.

### /arch (vec-assoc ownership + 0611 ratify) — RULED (2026-07-16)

Two design prerequisites ruled; binding records committed. **No code landed, no
build run** (a `/dev` typecheck wave may be concurrent).

**1. The vec-assoc ownership-summary class (R-W2-1) — RULED; recommend CARRY to
S111.** Binding record: `design/arch/ownership-inference.md` **§3.7**. The root
cause is THREE coupled layers, one deeper than the review's framing:
(i) `ResultMode` has no representation for the COW truth (fresh-OR-alias-of-
param-0, decided at runtime) — the Principle-20 gap that FORCED a false
declaration; (ii) the declared fact table (`ownership_facts.rs:93–109`) declares
`vec-set`/`vec-push` `result: Fresh` — false on the rc==1 in-place arm; (iii)
the declared-leaf facts are **unreachable from prelude-fallback modules**
(`ClusterEnv::summary_of` → the fallback-less `resolve_terminal_entry_and_home`,
`checker.rs:1861/1632`) — so `transfer.rs:590` defaults to the same false
`Fresh`, and, wider than the filed defect, the ENTIRE §3.1(a) declared-fact
precision (Borrowed `str-eq`/`vec-len`, `vec-get` projection) is silently dead
in production modules. Ruling = **candidate (a) with a mandatory reachability
leg; candidate (b) REJECTED**:
- `ResultMode::MayAliasOf(usize)` joins `cranelisp-types` (`CACHE_SCHEMA_VERSION`
  **19→20** + types `public-api.txt` + `interfaces.md` cascade, all in the
  implementing change-set); `vec-set`/`vec-push` declare `MayAliasOf(0)`; the
  ownership envs gain the one prelude hop so declared facts are REACHABLE; the
  transfer walk joins `MayAliasOf(k)` with arg k's origin (never collapses to
  Fresh); `origin_to_result_mode` publishes `MayParam` as `MayAliasOf` (hard
  `AliasOf`/`ProjectionOf` reserved for provable unconditional claims). Backend
  `return_is_fresh_by_summary` untouched — its binary `== Fresh` read keeps
  protect for any new variant (safe by construction).
- The `:590` `unwrap_or(Fresh)` **stays** — ruled co-sound with the ⊤-`Owned`
  param default under the Decision-24 consuming convention (the call-site
  transfer inc protects alias returns); the premise fails only for a callee
  whose EMISSION borrows a param and may return it — exactly the inline COW
  pair, which must carry declared+reachable facts. Flipping the default =
  broad protect re-emission/CLIF churn for zero soundness gain.
- **The W2 `return_cow_source` recognizer is NOT deleted — RE-SCOPED**: its
  safety role is subsumed by the corrected summary; it stays as the
  leak-exactness optimization for the direct shape (the summary-driven protect
  over-incs the copy arm by one — retain-side residual, pinned in §3.7). Its
  rustdoc corrects per R-W2-2 in the fixing change-set; the walk-emitted
  per-site-fact generalization (S111+) deletes it.
- **Golden impact**: emission-affecting by design; the 5 `golden_clif_w0b`
  classes likely hold (lenient entries are outside the ownership universe) but
  the `clif_baseline`/`ownership_fences` corpus may drift — re-baseline SCOPED
  + attributed per MANIFEST.md in the fixing change-set (S102 §6.2 discipline).
- **Fix-vs-carry: CARRY to S111** as ONE coordinated types+primitives+typecheck
  change-set (backend rustdoc-only). It is a types-ABI + schema-bump change that
  activates dormant increment-I precision corpus-wide — its own wave with fence
  re-verification, not a rider on S110's schema-19 tail. **`/testing` action
  (S110, now):** commit the two sibling repros failing-not-ignored (let-wrapped
  + match-arm COW-return, REPL + `--link` faces) — the durable record and the
  S111 trigger (no FIXME per the failing-test rule). The B3.2 rustdoc falsity
  (`fn_compiler.rs` "sound for *any* body shape") corrects in the fixing
  change-set. **`/qa`**: FIXME **0623** — body-shape × branch × face matrix +
  the copy-arm leak fence + the declared-fact reachability fence.

**2. FIXME 0611 — carrier (A) RATIFIED as recommended; 0611 DELETED.** Binding
record: `design/arch/bounded-contexts.md` §2 (the "unresolved-return-poly-
dispatch diagnostic" paragraph). `CheckResult.unresolved_dispatch:
Vec<UnresolvedDispatchSite>` (`{ span, method, gap: DispatchGap }`), **all
typecheck-local** — no `cranelisp-types` home, no schema bump (empty for every
valid program), cost = one typecheck `public-api.txt` field regen. The backend
defence-in-depth consumer is DECLINED (backend is grep-zero-resolver; the W2
0585 backstop already gives the honest backend-side error without dispatch
knowledge). (B) rejected (schema bump for an always-empty error map); (C)
rejected (int re-derivation, Principle 24 + the `(add2 3 4)` false-positive
re-import). **Pin for the W-RD `/dev` (typecheck+int) wave:** typecheck
computes the set at finalize (dispatch-outcome-grounded, §3 of
`return-poly-dispatch-signal.md`); int consults it at exactly
`src/exe.rs::validate_main` + the REPL `__expr` eval path, emitting the ONE
§3.11 wording; the wave ALSO carries the **0585 die-leg** — the §3.11
finalization gate (`find_ambiguous_value_position`) must fire for a top-level
polymorphic VALUE so VP-3/4/5 die check-side with `"ambiguous"` (same
`finalize.rs` seam — one wave, two legs). FIXME **0624** (target `/design`
typecheck) records the §5 status flip — resolved WITHIN the W-RD wave's design
touch, not a wave-gate blocker.

**Next skills:** `/sprint` — dispatch W-RD (unblocked: 0611 resolved) +
`/testing` (sibling repros) this sprint; schedule the §3.7 S111 change-set.
`/qa` — action 0623 into the plan.

### /dev (W-TC 0590)

**Task.** Landed the four-mirror `TypeExpr` resolver convergence (FIXME 0590,
`design/typecheck/type-expr-resolver-convergence.md`). Typecheck-internal; no
`cranelisp-types` touch, no cache bump, `public-api.txt` byte-identical (`mod
resolve` private, zero baseline hits — confirmed).

**Four call sites collapsed onto the ONE `resolve::resolve_type_expr`** behind a
`TypeExprCtx { resolve_terminal, mint_free_var, self_type, self_params, con_vars,
scalar_fastpath }` head-resolution context (data-only, no recursion):
- `registry.rs::build_method_type` (trait-decl sig) → `resolve_trait_sig_type_expr`
  (`self_type = Some(Var(self_id))`, `self_params = trait_type_params`).
- `registry.rs::register_hkt_trait` (HKT decl sig) → `resolve_hkt_sig_type_expr`
  (`con_vars = Decl(con_var_map)`).
- `impl_check.rs::check_impl_method` (trait-impl sig) → `resolve_trait_sig_type_expr`
  (`self_type = Some(concrete_self)`, a concrete ADT).
- `impl_check.rs::check_hkt_impl_method` (HKT impl sig) → `resolve_hkt_impl_type_expr`
  (`con_vars = Impl { names, target }`).

**Deleted mirrors** (`traits/type_resolve.rs`): `resolve_trait_type_expr`,
`resolve_type_expr_hkt`, `resolve_type_expr_hkt_impl`, plus their now-dead
`type_from_intrinsic_ref` helper and the whole `resolve_trait_type_expr` unit
suite (re-homed onto the canonical resolver's tests, now covering `Self` +
con-var arms). Step A: `form.rs::check_type_expr` dropped `collect_type_var_ids`,
mints on-miss via `resolve_annotation_type_expr_in_module` (F2/0589 `/`-guard now
applies to platform sigs too). Dead `next_id_snapshot`/`commit_next_id` removed;
`unify::fresh_var` gated `#[cfg(test)]`. Step C rustdoc corrected (trait/HKT sigs
mint via `Some`; they DO route the one resolver now).

**The never-error `Named` fabrication arms are DELETED** — an unknown Named in a
sig routes through `resolve_terminal` and errors (§3 ruling). The var_map value
type folded `Type → TypeId`; the trait-type-param→self aliasing moved onto
`self_params`. The bare-scalar fast-path (`Int/Bool/Float/String`) is retained
BUT gated `scalar_fastpath` — ON only in the three sig contexts (former mirror
behaviour), OFF in deftype/annotation/platform (zero regression: bare `:Int`
without import still errors per §8.9.1). Gating this was required — an
unconditional fast-path regressed two spec_08 negatives.

**Blast-radius scout (before the fabrication flip):** grepped every HKT
deftrait/impl sig across `tests/ stdlib/ examples/ exemplar/`. The only HKT sigs
are Functor/Foldable-style using con-var `(f a)`/`(f b)` heads + `(Fn …)` +
bare type-vars — ZERO bare user `Named` heads that relied on fabrication. No
stdlib/exemplar HKT impls at all. The `Ghosttype` HKT sigs are the TX-5/TX-6
tests themselves (expected to now error). Mirror-1 tightening is purely additive
(bare user types previously errored — nothing could rely on the error).
Conclusion: no legitimate program breaks at the flip.

**TX flips:** TX-5 (`hkt_trait_sig_unknown_named_errors_neg`) flipped GREEN
(unknown HKT Named now errors). TX-8/TX-9 (FV-13/FV-14 fences) hold GREEN. TX-6
covered by re-homed typecheck unit tier (`ctx_hkt_impl_unknown_named_errors_neg`
+ known-Named positive control). TX-10 co-reference pinned at `check_type_expr`'s
caller (`form/tests.rs::check_type_expr_free_var_coreference_and_distinctness`:
two `a` share one id, `a`≠`b`, `/`-qualified never mints).

**TX-1 is spec-ill-formed — FILED FIXME 0625 (`target: /testing`).** TX-1's test
writes the return type as capital `Self`, which spec/07-traits §7 line 57 says is
an ordinary named type that fails resolution (only lowercase `self` is the
keyword; the frontend maps only `self` to `SelfType`). The convergence target —
bare user type `MyType` resolving in a trait sig — is CORRECT (verified: `(m
[:MyType x] :MyType)` registers). TX-1 cannot flip GREEN against a spec-conforming
compiler without wrongly resolving capital `Self`. FIXME 0625 requests the
one-token test fix (`Self` → `self`); it flips GREEN with no compiler change.

**Baseline: 11 → 10** (TX-5 flipped; TX-1 blocked on the FIXME-0625 test fix →
9 once landed). Remaining 9: VP-3/4/5, R16/R17, spec_05 ×2, ownership_reuse,
SG-1 `derive` — W-TC adds none. `golden_clif_w0b` GREEN (5/5). Full suite: 4575
pass / 10 fail / 1 skip. Typecheck unit suite 702/702. Release gate clean
(`cargo check` lib+tests zero-warning; no new clippy lints).

**Fifth-mirror invariant holds:** zero `fresh_var`/`fresh_var_id` inside any
`TypeExpr`-matching function (only the checker-wrapper mint closures + a doc
ref); zero mint-on-miss `HashMap` insert in a `TypeExpr` walk outside
`resolve.rs` (registry's `con_var_map.insert` is pre-loop setup). A new
resolution context is a new `TypeExprCtx` construction — greppable for `/review`.

**Next skills:** `/review` (narrow typecheck) — change-set review. `/testing` —
action FIXME 0625 (TX-1 `Self`→`self`) so it flips GREEN.

### /testing (vec-assoc siblings + 0625) — LANDED (2026-07-16)

Two small test-authoring tasks off the W2 review + 0590 landing.

**Task 1 — vec-assoc sibling-UAF repros (the S111 carry TRIGGER).** Committed the
two R-W2-1 sibling shapes failing-not-ignored in
`tests/vec_assoc_param_mutate_return_uaf.rs`, mirroring the VA-1/VA-2 direct-shape
convention (REPL full-value face + `--link` deterministic-abort face per shape →
**4 test fns**; `--run` omitted — its exit is truncated mod 256, non-deterministic):

- **Let-wrapped** `(defn f [v i x] (let [r (vec-set v i x)] r))`:
  `vec_set_let_wrapped_param_returned_and_consumed_repl_yields_correct_value`
  (REPL, MUST be 99) + `vec_set_let_wrapped_param_returned_link_does_not_corrupt_heap`
  (`--link`, MUST exit 99).
- **Match-arm** `(defn m [v i x] (match i [_ (vec-set v i x)]))`:
  `vec_set_match_arm_param_returned_and_consumed_repl_yields_correct_value` +
  `vec_set_match_arm_param_returned_link_does_not_corrupt_heap`.

**RED-for-right-reason verified at HEAD** (manual repro + suite): REPL prints a full
garbage i64 (e.g. `3498111177686754982`, `-6689746335646098616`); `--link`
deterministically aborts `corrupted double-linked list` exit 134 — the exact
VA-1/VA-2 signature the W2 review reported. Each carries
`// spec: spec/12-runtime.md §12.1` + `// defect: class=rc-miscount
locus=crates/cranelisp-typecheck/src/ownership/transfer.rs:590 found=S110 owner=/dev`
(the S110-refined attribution: the `Fresh`-on-absence result default, per
`ownership-inference.md` §3.7). Header block cites §3.7 + R-W2-1 + the FIXME-0623
matrix gap; per the failing-test rule these carry no numbered FIXME (the tests are
the record + trigger). The existing GREEN direct-shape tests and
`vec_cow_value_use_leak.rs` (VA-4) were left untouched.

**Task 2 — FIXME 0625 (TX-1 ill-formed).** Changed the TX-1 method return type
`Self` → lowercase `self` (one token) in
`tests/spec_07_traits.rs::trait_method_sig_bare_user_type_resolves` + prose. Spec §7
line 57: capital `Self` is an ordinary named type that fails resolution; lowercase
`self` is the self keyword. TX-1 now flips **GREEN** with no compiler change (0590
already landed the bare-user-type resolution). Deleted
`design/arch/fixmes/0625-*.md` (resolved).

**Suite result (`cargo nextest run --no-fail-fast`): 4576 pass / 13 fail / 1 skip**
(~95s). RED set = 4 new vec-assoc siblings (above; trace to 0623/§3.7) + 9
pre-existing known-defect guards in untouched files (generic_value_use_mono ×3
VP-3/4/5, ownership_reuse chaining_toggle_off, spec_03_types ×2, spec_05_definitions
×2, stdlib_conformance SG-1). TX-1 is no longer RED. **No genuine regressions** — the
9 carry-overs all trace to open defects and live in files this task did not touch.

Count note: the dispatch predicted net 10 → 11 (2 siblings as 2 guards); actual is
10 → 13 because each sibling carries BOTH the REPL and `--link` face per the VA-1/VA-2
convention (2 fns/shape), and the dispatch itself specified both faces per sibling.
The pre-TX-1 baseline was 10 (the /dev W-TC entry's "10 fail"); TX-1 → GREEN nets it
to 9, +4 siblings = 13.

### /dev (W-RD) — §3.11 finalization gate: R16/R17 + 0585 die-leg (2026-07-16, LANDED)

Coordinated `cranelisp-typecheck` + `src/`(int) wave. **Baseline 13 → 8** (5 flips:
2 R16/R17 + 3 VP-3/4/5). One §3.11 finalization gate, one shared diagnostic, two
consumers + the check-side die-leg.

**The finalize signal (typecheck).** `program/finalize.rs::collect_unresolved_dispatch`
walks every defn body and records each **nullary `Self`-returning trait-method Apply**
whose return-directed dispatch never selected an impl. Grounded in the dispatch
OUTCOME, not surface concreteness. **Load-bearing timing fix:** the walk runs
BEFORE `sweep_post_pass_outputs` drains `state.expr_types` — computing it at the
end (post-sweep) made `method_return_dispatch_type` read an emptied map and
report EVERY return-poly site (incl. the resolved rows 13–15) as unresolved. It
is now computed immediately after `find_ambiguous_top_level_form`, where the
per-span types are still settled. Populates the ratified
`CheckResult.unresolved_dispatch: Vec<UnresolvedDispatchSite { span, method, gap:
DispatchGap }>` (typecheck-local, `result.rs`; no `cranelisp-types` edit, no
`CACHE_SCHEMA_VERSION` bump — stays 19). `method_self_in_return` /
`method_return_dispatch_type` widened to `pub(crate)`.

**0585 die-leg — class (a), check-side (VP-3/4/5).** `find_ambiguous_top_level_form`
no longer skips the synthetic `__expr` wrapper as "polymorphic": `__expr` is an
execution boundary, so its `allowed_vars` is not the sig-derived set but the
BENIGN stale vars from resolved dispatches (`collect_resolved_dispatch_result_vars`).
This flags a genuinely-free generic value ref (`gcount` in `(if c gcount gother)`)
while leaving a resolved-dispatch stale var (`r` in `(let [r (add2 3 4)] r)`)
untouched. `find_ambiguous_value_position`'s per-node verdict now consults the
dispatch OUTCOME at a dispatch position (`value_position_is_ambiguous`) instead of
raw `!is_concrete()` — the RD-3 fence. `AmbiguousForm::message` no longer leaks the
internal `__expr` binder (0568).

**Class (b) — int consumes the carrier at the two entry/eval seams it owns
(Principle 19).** One shared §3.11 diagnostic: `exe::unresolved_dispatch_error` +
`exe::first_dispatch_within` (span-containment filter). (1) REPL `__expr` eval —
`eval.rs::codegen_and_execute` rejects BEFORE codegen when the evaluated body span
contains a site (`(zed)`, `:Zeroable (zed)`), replacing the `__expr entry has no
GOT slot` leak. (2) `--run`/`--link` `main` — `exe::validate_main` (new
`unresolved_dispatch` param) rejects `(defn main [] (Pure (zed)))`, filtered to
main's own body span. The carrier crosses typecheck→int via the ratified route:
`check_forms` now returns `Result<CheckResult, CheckError>` (was `Vec<Warning>`);
threaded through `process_cluster_with_staging` → `ProcessedCluster.unresolved_dispatch`
(REPL) and persisted on `TypecheckProduct.unresolved_dispatch` at the commit seam
(read by `validate_main` for `--run`/`--link`). `TypecheckProduct` is not serialized
— no cache impact.

**Acceptance.** R16/R17 GREEN (`unresolved_return_type_dispatch_ambiguity_error_neg`,
`value_position_constraint_does_not_disambiguate_neg`); VP-3/4/5 GREEN
(`generic_value_{in_if_branch,in_match_arm,as_vec_element}_indeterminate_neg`); RD-3
fence GREEN (`arg_directed_dispatch_result_in_value_position_not_flagged`); RD-4/RD-5
must-holds GREEN (rows 13–15 `concrete_ascription_*` / `context_resolves_*` /
`nullary_return_poly_trait_method_dispatches_at_codegen` — an intermediate revision
regressed these via the post-sweep timing bug, fixed by the move). `golden_clif_w0b`
5/5 byte-identical (no codegen change for valid programs). Mode-uniform. typecheck
`public-api.txt` regenerated (the `check_forms` return type + `CheckResult` field +
`UnresolvedDispatchSite`/`DispatchGap`). Full suite **8 RED** — 4 vec-assoc siblings +
`ownership_reuse` + `deftype_ctor_trailing` + `multi_arity_main` + SG-1 `derive`;
every RED traces to a known open defect (no genuine regression).

**FIXME 0624** (target `/design` typecheck): the §5 status flip in
`design/typecheck/return-poly-dispatch-signal.md` is a `/design`-owned doc edit
outside `/dev`'s boundary — **left open for `/design`**. Not a wave-gate blocker.

### /dev (0604) — index-feed isolation: IN-MEMORY half landed, defect RE-SCOPES to foreground (2026-07-16)

Narrow-deployed `src/` (int), `src/session_v4/index_worker.rs`. **LOCATE-before-patch
(mandatory heisenbug discipline) yielded a re-scope, not a fix at the named seam.**

**Decisive finding (instrumentation + static proof).** The 0604 recipe is
`--run --no-cache`; under it the background index feed is **provably inert**:
`arm_importable_index()` is REPL-only (`main.rs:342`), and a temporary `eprintln`
at the branch entry measured **`index_one_module` firing 0× under `--run`, 39×
under REPL**. `--no-cache` gates the cache channel besides. So the design contract's
prime suspect (the §3.3 §25.5 cache channel) **cannot** be the writer for the recipe
— this is the contract's own §4 re-scope arm, confirmed. The residual phantom writer
is on the **FOREGROUND** concurrent-compile path (num.bits + num.bits.test + prelude +
prelude's re-exported domain modules). Even REPL-with-cache cannot produce THIS
phantom structurally (the index writes `num.bits.meta`, never `prelude`'s table; the
private submodule `num.bits.test` is never indexed). The write is **quiet in the /dev
environment**: 0 fires across ~175 iterations (`--run --no-cache`, clean-cwd REPL, and
REPL-with-cache).

**Landed (the ratified IN-MEMORY isolation half, `index-worker-isolation.md` §3.1/§3.2):**
- §3.2 prelude-fallback snapshot — `checked_typecheck_module` reads a private
  `shared.prelude_fallback.clone()`, so no live `&shared.*` map is threaded into any
  index install/typecheck/register call (the §5 grep's map-threading half is total).
- §3.1 stale docstrings rewritten (top-of-file, `index_branch_c`,
  `checked_typecheck_module`) — the retired mutate-live/`process_cluster`/"REMOVE the
  residue (R13)" framing is gone; docs describe the S91 private-substrate model.
- Unit test `index_typecheck_mutates_no_live_shared_state` (fail-on-revert on the
  in-memory isolation). Twin guards (`spec_08_prelude_outer_scope.rs`) stay GREEN.

**NOT landed — §3.3 cache-channel severance DEFERRED → FIXME 0626 (target `/design` int).**
Reverted after finding it (a) does not fix 0604 (writer is foreground) and (b) reddens
the baseline: it retires §25.5, breaking 3 committed e2e pins
(`search_branch_c_stale_meta_typechecks_writes_meta`,
`search_burndown_arms_at_repl_startup_neg_not_on_first_search`,
`search_index_to_import_is_meta_cache_hit` — `agent.md §25.1/§25.5`). The §25.5
retirement needs a /design-coordinated wave (agent.md §25 + /qa test updates + /dev
severance together), not a unilateral /dev break.

**Re-scope actions:** FIXME 0604 re-targeted `/dev` → `/qa` (foreground writer needs
re-attribution + a repro), annotated with the disposition; the
`spec_08_prelude_outer_scope.rs` repro-family `// defect:` retagged
`class=enumeration-miss` → `class=shared-state-write-race`, owner `/qa`. Do NOT delete
0604 (defect not closed).

**Verify-after-fix.** ≥25× recipe sweep vs real stdlib: 0/30 `--run` + 0/30 REPL
(== pre-fix baseline — the recipe never engaged the index feed, so the change cannot
regress it). `concurrency_capacity::same_token_capacity_...` = its OWN defect: FAILS
CONSISTENTLY ~151–156ms vs a 150ms overlap threshold in `--run` (index inert; not
this change) — attribute separately to `/qa` (effect-concurrency track). SG-1 `derive`
failure is the quasiquote/0605 issue, NOT num.bits (num.bits compiles clean in the
37-module gate here). **Baseline unchanged (8 RED); release gate clean
(check/clippy zero warnings in the touched file).**

### /dev (C-4) — RE-ATTRIBUTED to typecheck (2026-07-16, NO int fix landed)

Dispatched to `src/`-int on the S109 hypothesis (int overload-batch path,
`lifecycle.rs::lookup_main_code_ptr` mis-key/mis-register). **Isolation refutes
that hypothesis — the root is in `cranelisp-typecheck`, not int.** The /qa §H
disposition's pre-planned re-attribution arm (SPRINT.md line 628-631, "explicit
re-attribution arm if the seam lands in typecheck") is now TRIGGERED.

**Isolated root (present-but-not-compiled, upstream of int).** With the C-4
repro (`(defn h ([:Int x] x) ([:Int x :Int y] x))` + `(defn main [] (Pure (h 7)))`,
PrimitivesOnly), int-side instrumentation of `lookup_main_code_ptr` shows `main`
IS present as a `ModuleEntry::Def`, but `code=None`, `got_slot=None`, and
`kind = UserFn { fn_state: Polymorphic }` with scheme `Fn([], IO Var(5))`,
`type_vars: [5]`. The single-arity control gives `main` = `Concrete { got_slot: 1 }`,
`code=Some`. So int is behaving CORRECTLY: `derive_codegen_batch` rightly declines
to codegen a `Polymorphic` `main`, and `lookup_main_code_ptr` rightly reports no
callable code. The "entry module has no `main` function" text is a downstream
SYMPTOM of a spuriously-polymorphic `main`, not a mis-key/mis-register in int.

**Why `main` is spuriously polymorphic (typecheck pass ordering).** `main`'s body
call `(h 7)` targets an OVERLOADED base, so `infer.rs:588-603` DEFERS resolution —
pushes a `pending_overload_resolution` with a FRESH return var and returns that var
as `(h 7)`'s type. In `finalize.rs::finalize_check_result_inner` the caller schemes
are generalized at `regeneralize_defn_schemes` (line 815 AND line 862), but
`resolve_pending_overloads` — which unifies that fresh return var with the selected
variant's `Int` return (`register.rs:509`) — does not run until line 904, AFTER both
generalizations. So `main` is generalized while `(h 7)`'s return is still free →
quantified `Var(5)` → `Polymorphic`. This is the exact pattern the FIXME-0349
comment (finalize.rs:855) already documents for `pass4_monomorphise`'s caller-var
pinning, applied to overload-resolution pinning instead of mono pinning.

**Mode-uniform, NOT a mode-divergence.** The S109 `// defect: class=mode-divergence`
label is imprecise. In the REPL the SAME `main` displays polymorphic
`:(Fn [] (primitives/IO a))` and `(main)` raises the §3.11 ambiguity error
("...polymorphic value monomorphised in `user/main$`..."). Both modes exhibit the
identical spurious polymorphism; only the SURFACE differs (REPL: §3.11 ambiguity
gate on `main$`; `--run`: the "no main" misdirect). The real axis is
"overloaded-call-from-a-defn-body vs overloaded-call-as-top-level-expr" — and under
`--run`/`--link` `main` is always a defn body. This is the R16-family
result-var-monomorphisation seam the typecheck CLAUDE.md flags as a "coordinated
seam not yet landed".

**Confirmed fix locus + the trap (for the typecheck owner).** A re-generalize after
`resolve_pending_overloads` (finalize.rs:904) flips the repro to the correct exit 7
(verified locally, then reverted — NO change landed). BUT the naive
`self.regeneralize_defn_schemes(state, accumulator)` at line 905 regresses
`program::tests::test_fn_registered_as_mono_root_gets_concrete_instance` — a third
regeneralize demotes the test-fn mono-root's minted concrete scheme back to poly,
exactly the ordering hazard the finalize.rs:868 comment warns about
(`register_test_fn_mono_roots` must run AFTER both regeneralizes). So the fix must
be more surgical than a blind third pass (candidates: resolve pending overloads
BEFORE the second regeneralize + re-run mono-root registration after; or a targeted
re-generalize scoped to callers of overloaded fns). This is typecheck-internal
pass-ordering work requiring the crate owner — an int patch would be a Principle-8
compensation for a typecheck defect.

**Disposition.** No int source change landed; working tree clean. Baseline stays
**8 RED** (C-4 does NOT flip this deployment). The committed guard
`multi_arity_call_from_main_batch_no_main_neg` remains the record — RED, un-ignored.
Handoff to `/sprint` → `/qa`: re-scope C-4 to a `cranelisp-typecheck` /dev
deployment; `/testing` should update the `// defect:` line to
`class=wrong-reject locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner`
(generalize-before-overload-resolution ordering) `owner=/dev`, dropping the
`mode-divergence`/`lifecycle.rs` attribution, once the typecheck fix lands.
Separately (lower priority, genuinely int-side usability): `lookup_main_code_ptr`
conflates "no `main` Def" with "`main` Def exists but uninstantiable/uncompiled" —
the latter deserves a clearer diagnostic than "entry module has no `main` function",
but improving it would NOT flip the test (which asserts exit 7) and is orthogonal to
the fix.

### /dev (C-4 typecheck fix) — LANDED (2026-07-16, `cranelisp-typecheck`)

Re-attributed C-4 fixed at the diagnosed locus: `program/finalize.rs::
finalize_check_result_inner` pass ordering. **The fix + the trap, resolved.**

**Root confirmed as diagnosed.** `(defn main [] (Pure (h 7)))` calling overloaded
`(defn h ([:Int x] x) ([:Int x :Int y] x))` defers `(h 7)` at `infer.rs` (the
`state.overloads` guard mints a fresh return var, pushes a
`pending_overload_resolution`). `resolve_pending_overloads` (`register.rs`) is what
unifies that var with the variant's concrete `Int` return — but it runs at the
Pass-5 seam, AFTER both `regeneralize_defn_schemes` passes. So `main` was generalized
while its return var was free → quantified → slot-less `Polymorphic` `(Fn [] (IO a))`
→ backend correctly declines codegen → the "no `main`" misdirect.

**Why the naive fix fails (the pass-order dependency the int note under-specified).**
The obvious move — run `resolve_pending_overloads` BEFORE the second re-generalize —
REGRESSES `multi_clause_defn_self_call_is_ambiguous_not_panic`. Traced with
instrumentation: `find_ambiguous_top_level_form` (the §5.1.2 clause-independence
gate) runs at line ~909 and is a GATE that early-returns `Err` BEFORE
`resolve_pending_overloads` at ~928. For a self-recursive multi-clause `sum-to`, the
1-arg clause's self-call `(sum-to n 0)` matches the sibling `sum-to$Int+Int` mangled
variant; resolving it EARLY unifies the clause's own unpinned param `n := Int`
(spurious cross-clause type acquisition, forbidden by §5.1.2), which erases the
ambiguity `find_ambiguous` must report. So the overload drain MUST stay after
`find_ambiguous`. That rules out moving it before the re-generalize.

**The fix (scoped reslot — the note's second candidate).** Left
`resolve_pending_overloads` at its Pass-5 position (gate order preserved). Added
`regeneralize_only_polymorphic` (new `pub(super)` method) called immediately after
the overload/auto-curry drain. It is `regeneralize_defn_schemes` with a
**`Polymorphic`-only gate**: it re-generalizes + reslots ONLY entries currently in
the `Polymorphic` state, collapsing a now-concrete spurious-poly caller (`main`) to
`(Fn [] (IO Int))` `Concrete{slot}`. **The trap avoided:** a blanket third
`regeneralize_defn_schemes` UNCONDITIONALLY overwrites every `defn_type_vars` entry's
stored scheme (`*s = scheme`) — including the `Concrete` instances
`register_test_fn_mono_roots` minted (whose `defn_type_vars` signature is still the
pre-mint poly `(Fn [] (Option a))`), demoting them (breaks
`test_fn_registered_as_mono_root_gets_concrete_instance`). The `Polymorphic`-only
gate skips every `Concrete` entry (mono-roots and ordinary concrete defns alike), so
no demotion.

**Verification.**
- `multi_arity_call_from_main_batch_no_main_neg` → GREEN, **exit 7**, mode-uniform:
  `--run` exit 7, `--link`-then-run exit 7, REPL `main : (Fn [] (primitives/IO
  primitives/Int))` concrete + `(main)` → `:primitives/Int 7` (the §3.11 `main$`
  ambiguity is gone).
- `test_fn_registered_as_mono_root_gets_concrete_instance` stays GREEN;
  `multi_clause_defn_self_call_is_ambiguous_not_panic` stays GREEN (the two hazards).
- Unit guard added at the seam:
  `program::tests::overloaded_call_caller_generalizes_over_resolved_return_not_deferred_var`
  (fail-on-revert verified — caller reverts to `Polymorphic (Fn [] Var)`).
- Typecheck unit suite 703/703 GREEN. Full suite: baseline **8 → 7** (C-4 flipped;
  remaining 7 = 4 vec-assoc siblings + ownership_reuse + deftype_ctor_trailing + SG-1
  `derive`). `golden_clif_w0b` GREEN (CLIF byte-identity — no codegen-shape change).
- No public-API/schema/cache impact (`regeneralize_only_polymorphic` is `pub(super)`;
  no `CACHE_SCHEMA_VERSION` touch). `cargo check`/`--tests` zero-warning;
  pre-existing crate-wide `result_large_err` clippy noise only, none new.

Handoff to `/testing`: the committed `// defect:` line on the repro is unchanged
(tests/ ownership) — it may now be retagged `class=wrong-reject
locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner
owner=/dev`, dropping the `mode-divergence`/`lifecycle.rs` attribution.

### /review (typecheck chain 0590+W-RD+C-4) — 2 BLOCKERS: gate/drain ordering composition (2026-07-16)

Reviewed `5ed07d60` (0590 resolver convergence) + `91b8b12f` (W-RD §3.11 gate) +
`303df28a` (C-4 scoped reslot), narrow typecheck (`program/finalize.rs` pass
ordering the focus). **Each change-set is individually sound and its claims
verified** — all 30 targeted flips/guards GREEN (R16/R17, VP-3/4/5, RD-3 fence,
rows 13–15, TX-1/TX-5, multi-arity-main, mono-root + self-call hazard units,
`golden_clif_w0b` 5/5 at HEAD); public-API claims exact (0590/C-4 zero baseline
diff, W-RD's carrier regen matches; carrier not serialized — no schema bump
needed); 0590's fifth-mirror invariant holds (ONE `TypeExprCtx` construction at
`checker.rs::resolve_type_expr_ctx`, zero mint inside any `TypeExpr` walk;
blast-radius scout corpora-complete, the non-HKT direction purely additive).
C-4's gate answers all three probes: mono-root NOT demoted, non-main (`g`) and
multi-sig (`k`) callers collapse via the scoped pass + 0432 refresh, `empty`/`id`
stay genuinely `Polymorphic`.

**But the COMPOSITION is not sound.** `find_ambiguous_top_level_form` (§3.11
gate, finalize.rs:974) carries two duties with incompatible timing: the §5.1.2
clause-independence leg MUST run before `resolve_pending_overloads` (993 — the
C-4-documented constraint), while the §3.11.1 value-position scan MUST run after
it. Pinning the whole pass pre-drain breaks the §3.11 gate in BOTH directions on
deferred multi-arity overload calls (`infer.rs:585` mints an unresolved fresh
ret var the gate then reads):

- **BLOCKER B1 (wrong-reject, W-RD die-leg).** REPL `(defn h ([:Int x] x)
  ([:Int x :Int y] x))` then `(let [r (h 7)] r)` → spurious `ambiguous type …
  (spec §3.11)` for a valid program (both arities; probe-verified, pristine
  cwd + `(import [primitives [*]])`). `collect_resolved_dispatch_result_vars`
  exempts only TRAIT-dispatch stale vars; a pending-overload ret var is neither
  benign-listed nor trait-gated in `value_position_is_ambiguous`, so the
  surface-concreteness verdict false-fires. The RD-3 fence covered one cell of
  the dispatch-variant family (trait arg-directed) — multi-arity overload
  deferral is the uncovered variant (the standing coverage-matrix class).
  Bare `(h 7)` and `:Int (let …)` are fine; auto-curry is immune (type settles
  at infer).
- **BLOCKER B2 (wrong-accept, C-4 placement).** `regeneralize_only_polymorphic`
  (1024) runs AFTER the gate, so a defn spuriously-poly at gate time takes the
  §3.11.3 poly-skip, is then collapsed to `Concrete{slot}`, and codegens with a
  NEVER-SCANNED body. Probe: `(defn main [] (let [u []] (Pure (h 7))))` --run →
  exit 7, while the control `(defn main [] (let [u []] (Pure 3)))` correctly
  dies `ambiguous … polymorphic value bound in main` (exit 1). The unpinned
  `(Vec a)` binding bypasses the spec-MUST §3.11.1 reject.

Root cause (shared, and the FIXME-0349 recurring class NOT converged — now a
THIRD instance): pass4-mono pinning got the 2nd full regeneralize (0349), the
overload-drain pinning got the scoped 3rd pass (C-4), and now the READ-side
consumers (gate + benign-var set) sit mis-positioned against the same late
pinning. "Settled" is encoded positionally, not representationally (Principles
18/20); three regeneralize-family passes (`regeneralize_defn_schemes` ×2,
`resettle_polymorphic_schemes`, `regeneralize_only_polymorphic`) now share
near-identical reslot bodies.

**Fix direction (for /dev typecheck, one wave):** split the gate's duties —
run the §5.1.2 clause-independence leg pre-drain (unchanged position), then
`resolve_pending_overloads` + `resolve_auto_curry` + the C-4 scoped reslot, then
the §3.11.1 value-position scan AND (optionally) `collect_unresolved_dispatch`
post-drain but still pre-`sweep_post_pass_outputs` (1044 — `expr_types` stays
live, so the W-RD rows-13–15 timing constraint is preserved). Post-drain, B1's
fresh var is unified concrete (no false fire) and B2's collapsed caller is
`Concrete` (body scanned). Re-verify RD-3 + rows 13–15 + VP-3/4/5 + both C-4
hazard units at the new positions.

**Important I1:** the stale comment at finalize.rs:991–992 ("overloads and
auto-curry already resolved per-defn") documents a FALSE invariant —
`resolve_pending_overloads` has exactly ONE call site (finalize:993); nothing
drains per-defn. It plausibly steered both waves' placement reasoning; fix with
the wave. **Important I2 (route /design typecheck, with /arch visibility per
the recurrence rule):** converge the regeneralize family + give "drained/
settled" a representational carrier instead of positional convention — the
0349-class has now recurred three times. **Minor M1:** `collect_unresolved_
dispatch` walks only `TopLevel::Defn` bodies of the cluster and consumers filter
to main/`__expr` spans, so an indirect shape (`(defn f [] (zed)) (defn main []
(Pure (f)))`) still gets the "no main" misdirect, and a trait-impl method body
site is unrecorded — consistent with the ratified scope, diagnostic-quality
residual only.

**Gating verdict: NOT CLEAN as composed — 2 Blockers.** No revert warranted
(the three landings' own targets are real, additive, and byte-identical on
codegen; the two defects are new corner shapes, not regressions of prior
GREENs), but the chain must not be called done: `/qa` should attribute both
shapes (`class=wrong-reject` / `class=wrong-accept`,
`locus=finalize.rs::finalize_check_result_inner` gate/drain ordering), `/testing`
commit the two failing-not-ignored repros (B1: REPL + the two-arity sibling;
B2: --run + REPL faces, with the concrete-control positive), and `/dev`
(typecheck) land the duty-split in-sprint. Per the failing-test rule these need
no numbered FIXMEs once the repros land; I1/I2 ride the fix wave / /design.

### /testing (B1/B2 repros + C-4 retag) — LANDED (2026-07-16)

Committed the two Blocker repros the typecheck-chain review found, both verified
RED-for-right-reason at HEAD (`939bda93`) before commit, plus retagged the now-GREEN
C-4 guard. **Baseline 7 → 9** (2 new Blocker guards). Suite: 4593 tests, 9 RED,
1 skipped, ~86s (build-inclusive).

**B1 — wrong-reject** `tests/spec_03_types.rs::multi_arity_overload_call_in_let_not_spuriously_ambiguous`.
REPL `(defn h ([:Int x] x) ([:Int x :Int y] x))` + `(let [r (h 7)] r)` spuriously
errors `ambiguous type … (spec §3.11)`; MUST yield `:primitives/Int 7`. Three faces
in one fn: (1) 1-arg clause via `let` (the primary RED — fails on the `ambiguous`
assertion); (2) the two-arity sibling `(let [r (h 7 8)] r)` — ALSO wrong-rejected
today (confirmed manually, span 8..15), a second RED cell of the same gate/drain
race; (3) a GREEN `--run` mode control (`(defn main [] (let [r (h 7)] (Pure r)))`
exits 7) proving the REPL rejection is spurious — the defect is mode-divergent.
`// defect: class=wrong-reject locus=…finalize.rs::finalize_check_result_inner found=S110 owner=/dev`.

**B2 — wrong-accept** `tests/spec_03_types.rs::unpinned_vec_in_main_calling_overload_rejected_run_neg`.
`--run` `(defn main [] (let [u []] (Pure (h 7))))` (same `h` in scope) exits 7,
bypassing the §3.11.1 unpinned-`(Vec a)` reject; MUST reject (non-7 / `"ambiguous"`).
Primary RED = the `--run` exit-7 assertion. Bundled GREEN concrete control
(`(defn main [] (let [u []] (Pure 3)))` → exit 1, `ambiguous … polymorphic value
bound in main`) isolates the overload-deferral leak from the `[]`-scan itself. Also
mode-divergent: the REPL face of the same shape correctly rejects the unpinned `[]`
(span 8..10) — only `--run` leaks.
`// defect: class=wrong-accept locus=…finalize.rs::finalize_check_result_inner found=S110 owner=/dev`.

**C-4 retag** `tests/spec_05_definitions.rs::multi_arity_call_from_main_batch_no_main_neg`
stays GREEN (C-4 fixed `303df28a`). Retagged from the REFUTED `class=mode-divergence
locus=src/session_v4/lifecycle.rs::lookup_main_code_ptr` to `class=wrong-reject
locus=…finalize.rs::finalize_check_result_inner found=S110 owner=/dev`; comment
moved to past tense (the batch entry was never emitted because typecheck left `main`
spuriously polymorphic — an int/GOT-slot symptom, typecheck root cause).

RED set at HEAD (9): the 2 new B1/B2 above + the 7 pre-existing carries
(`ownership_reuse::chaining_toggle_off_allocates_intermediate`;
`spec_05_definitions::deftype_ctor_trailing_form_after_field_bracket_rejected_neg`;
the four `vec_assoc_param_mutate_return_uaf::*`;
`stdlib_conformance::stdlib_all_public_modules_compile_and_run`). These 9 all
trace to open defects — no genuine regression. The B1/B2 pair flips GREEN when
`/dev` (typecheck) lands the gate-duty-split (run §5.1.2 leg pre-drain, §3.11.1
scan post-drain but pre-`sweep_post_pass_outputs`).

### /dev (finalize duty-split, B1/B2) — LANDED (2026-07-16, `cranelisp-typecheck`)

Split the §3.11 gate's two timing-incompatible duties in
`program/finalize.rs::finalize_check_result_inner`; both Blockers flip GREEN,
mode-uniform, no re-break. Baseline **9 → 7**.

**The split (which leg moved where).** `find_ambiguous_top_level_form` now takes
an `AmbiguityScanPhase` and scans each defn in EXACTLY ONE phase, partitioned by
`defn.variants.len() > 1`:
- **LEG 1 — `ClauseIndependence` (MULTI-ARITY defns), PRE-drain, UNCHANGED
  position.** Still called at the old gate site, BEFORE `resolve_pending_overloads`.
  A multi-clause self-recursive defn's per-clause param vars must be verdicted
  while UNPINNED, else a deferred self-call acquires a sibling clause's concrete
  param type and masks the ambiguity (`multi_clause_defn_self_call_is_ambiguous_
  not_panic`, `sum-to`). Multi-arity behaviour is byte-for-byte what it was.
- **LEG 2 — `ValueScan` (SINGLE-CLAUSE defns + `__expr`), POST-drain, MOVED.**
  Now called AFTER `resolve_pending_overloads` + `resolve_auto_curry` + the C-4
  `regeneralize_only_polymorphic`, and BEFORE `sweep_post_pass_outputs` (which
  drains `state.expr_types` the scan reads by span). Post-drain, B1's `(let [r (h
  7)] r)` fresh overload ret var is unified to the variant's concrete `Int` (no
  false-reject); B2's `main`, spuriously-`Polymorphic` at drain time, is collapsed
  to `Concrete` by C-4's scoped regeneralize so its unpinned-`[]` body is SCANNED
  rather than §3.11.3 poly-skipped (no false-accept).
- **`collect_unresolved_dispatch` (W-RD 0611 signal) moved with LEG 2** — same
  pre-`sweep_post_pass_outputs` window (`expr_types` still live); the drain doesn't
  touch trait-method dispatch resolution, so the signal is unchanged by the move.

**Benign-var exemption extended.** `collect_resolved_dispatch_result_vars` (the
`__expr` `allowed_vars` source, previously trait-dispatch only — the RD-3 fence)
now ALSO collects the free vars of a RESOLVED multi-sig/overload call's recorded
result: an `Apply` span carrying a `ResolvedCall::SigDispatch`. Closes B1's
2-arity sibling cell (`(let [r (h 7 8)] r)`) with the same discipline — a
genuinely-unresolved overload leaves no `SigDispatch` and is not exempted.

**Mode reconciliation.** The fix is at the shared finalize seam, so all three
modes agree. Verified: B1 → REPL `:primitives/Int 7`, `--run` exit 7, `--link`
exit 7; B2 → REPL/`--run`/`--link` all reject exit 1 with the §3.11.1
`ambiguous … polymorphic value bound in `main`` message.

**I1 fixed.** The false-invariant comment at the old finalize:991–992 ("overloads
and auto-curry already resolved per-defn") is replaced — `resolve_pending_overloads`
has exactly ONE call site (it is THE single drain; `infer.rs` defers, never
resolves per-defn), and the new comment states the single-drain ordering the
LEG-2 scan depends on. **I2 out of scope** (regeneralize-family convergence →
/design/arch, S111) — a comment pointer only, no attempt.

**Verification (all must-holds GREEN, re-run explicitly).** B1
(`multi_arity_overload_call_in_let_not_spuriously_ambiguous`, all 3 faces) + B2
(`unpinned_vec_in_main_calling_overload_rejected_run_neg` + concrete control)
flip GREEN. Held: rows 13–15 (`concrete_ascription_*`, `context_resolves_*`,
`nullary_return_poly_trait_method_dispatches_at_codegen`), RD-3
(`arg_directed_dispatch_result_in_value_position_not_flagged` — via the
`generic_value_*_indeterminate_neg` fences), VP-3/4/5 (`generic_value_in_if_branch`
/`_in_match_arm`/`_as_vec_element` mint+die), R16/R17
(`unresolved_return_type_dispatch_ambiguity_error_neg`,
`value_position_constraint_does_not_disambiguate_neg`), C-4
(`multi_arity_call_from_main_batch_no_main_neg`), the two C-4 ordering hazards
(`test_fn_registered_as_mono_root_gets_concrete_instance`,
`multi_clause_defn_self_call_is_ambiguous_not_panic`), TX-1/TX-5
(`trait_method_sig_bare_user_type_resolves`, `hkt_trait_sig_unknown_named_errors_neg`),
`golden_clif_w0b` 5/5 byte-identical. Full suite: **7 RED** (the 7 known carries,
all tracing to open defects — no genuine regression), stable across two runs.
typecheck lib 704/704 (incl. the new split-seam unit pin
`deferred_overload_return_var_in_let_value_resolves_post_drain`, fail-on-revert:
a pre-drain value scan false-rejects it). public-api.txt UNCHANGED (additions are
`pub(super)`); no schema/cache bump. clippy `-p cranelisp-typecheck --all-targets`
zero NEW lints (lib 103, lib-test 134 — clean baseline).

**One-off observation for /qa/testing (NOT this fix's regression):** in ONE of
two full-suite runs, `agent::y_short_flag_errors_on_non_agent_build` (a
subprocess CLI-flag test, `#[cfg(not(feature = "agent"))]`, unrelated to
typecheck) FAILED at seq 673 under concurrent link-test load; it PASSES in
isolation and on both the clean full run and the repeat with-change full run.
Load-sensitive subprocess behaviour in that test, orthogonal to the duty-split.

### /review (finalize duty-split re-review) — CLEAN, chain closeable (2026-07-16, `cranelisp-typecheck`, `8c0fec36`)

Focused re-review of the B1/B2 duty-split fix. **Gating verdict: the duty-split
is COMPLETE — no partition gap, no new wrong-accept; the typecheck chain is
closeable.** Zero Blockers; one Important residual (pre-existing, NOT
introduced); two Minors.

**The one thing to prove — proven.** The `AmbiguityScanPhase` partition
(`defn.variants.len() > 1`) scans every defn in EXACTLY ONE phase, and LEG 1 is
not a narrowed "clause-independence-only" check — it runs the FULL scan body
(allowed-vars derivation, §3.11.3 poly skip, `find_ambiguous_value_position`
over every clause body) on multi-arity defns at the byte-identical pre-drain
position (diff-verified: the multi-arity path's only changes are the phase
filter and a rename; the SigDispatch exemption feeds only the `is_entry_eval`
branch, which is LEG-2/`__expr`-only). Live probes at HEAD (fresh binary,
primitives-only prelude, clean cwd):
- **Multi-arity + unpinned `[]` in a clause body** (`(defn f ([:Int x] (let [u
  []] x)) ([:Int x :Int y] x))`) → §3.11.1 REJECT, REPL and `--run`, with the
  0576 clause-arity message. NOT silently accepted — the feared B2-mirror-one-
  arity-up does not exist.
- **Multi-arity + `[]` + deferred-overload tail call** (clause ret = the
  overload's fresh ret var — the shape that would poly-skip if multi-sig defns
  took the §3.11.3 skip) → still REJECTS at the `[]`. Multi-sig defns never
  take the poly skip (base-name `defn_type_vars` miss ⇒ `allowed_vars` empty ⇒
  always scanned strictly), so no spuriously-poly multi-arity wrong-accept
  window exists.
- **`__expr` adjacency**: `(let [u []] (h 7))` and `(let [r (h 7)] (let [u []]
  r))` both reject AT THE `[]` span — the new SigDispatch exemption does not
  over-exempt a sibling unpinned var.

**B1/B2 genuinely dead, mode-uniform** — re-probed live: B1 face 1 + 2-arity
sibling → `:primitives/Int 7`; B1 `--run` control exit 7; B2 `--run` exit 1
`ambiguous … bound in `main``, B2 REPL face rejects, concrete control rejects.

**Exemption discipline correct.** `ResolvedCall::SigDispatch` is recorded only
by `resolve_pending_overloads` on a successful resolution; a genuinely-
unresolved overload errors IN the drain (`no matching signature for 'h' with
arg types (Int, Int, Int)` — probed) and never reaches the scan carrying an
exemption. The exemption mirrors the RD-3 trait fence exactly.

**Ordering verified in source**: LEG 2 → `collect_unresolved_dispatch` →
`refresh_multi_sig_variant_ret_types` → `drain_accessor_collisions` →
`sweep_post_pass_outputs` — both span-map readers sit inside the pre-sweep
window; no early return between LEG 1 and LEG 2 on the success path.
`AmbiguityScanPhase` is `pub(super)` — no public-surface drift. Targeted
must-hold run: **27/27 GREEN** (B1 all faces, B2 + control, the new unit pin,
rows 13–15, RD-3 + both `generic_value_*_indeterminate_neg` fences, VP-3/4/5
mint+die, R16/R17, C-4 + both ordering hazards, TX-1/TX-5, `golden_clif_w0b`
5/5). I1's replacement comment is accurate (single-drain call-site claim
verified).

**Important R1 (PRE-EXISTING residual, not introduced — the B1 class one arity
up, wrong-REJECT direction):** a multi-clause defn whose clause body let-binds
a fully-determined deferred-overload call is still spuriously rejected:
`(defn h ([:Int x] x) ([:Int x :Int y] x))` +
`(defn g ([:Int a] (let [r (h 7)] a)) ([:Int a :Int b] a))` → `ambiguous type …
1-arg arity clause of `g`` at the `(h 7)` span, REPL AND `--run` (mode-uniform),
both let-bound-dropped and let-bound-returned variants; the single-clause twin
is fixed by LEG 2. Cause: multi-arity bodies are (correctly, per the C-4
constraint) verdicted PRE-drain, where the overload ret var is still fresh.
Pre-fix, ALL defns were scanned pre-drain, so this cell was equally wrong
before — the fix improved the class without completing it; completing it needs
a finer discriminator than defn shape (e.g. exempt-by-`SigDispatch` inside LEG
1 post-hoc, or a per-position deferral), which is I2/0349-class territory.
Disposition: `/qa` cell (the S108 variant-matrix category: defn-arity ×
ambiguity-source × position) + `/testing` repro (this note names it: the
`(defn g …)` two-liner above) + `/dev` follow-up — S111 acceptable; NOT a gate
on this chain.

**Minor M1:** stale rustdoc on `find_ambiguous_top_level_form` (finalize.rs
~456–459): "a bare-`Var` value type is a transient unresolved-dispatch shape
pinned by its use, skipped" — false since the full-concreteness tightening (a
bare var REJECTS unless dispatch-position/allowed; R1's probe fired on exactly
such a bare var). Pre-existing prose adjacent to the edited band; fix with the
R1 follow-up. **Minor M2 (observation only):** legit-poly multi-arity
`(defn p ([x] x) ([x y] x))` is accepted while `(defn q ([x] (let [v x] v))
([x y] x))` rejects with the §5.1.2 annotate-per-clause message — intended per
clause-independence (the message is purpose-built), but the accept/reject
asymmetry (bare-param return vs let-bound param use) is a variant-matrix cell
`/qa` may want pinned.

**Next skills:** `/sprint` — close the typecheck chain; carry R1 (+M1) as an
S111 candidate with the named repro; `/qa` — R1 + M2 matrix cells.

### /dev (0606) — `repl.rs` god-file decomposition (2026-07-16, LANDED behaviour-invariant)

Mechanical, behaviour-invariant move of `src/repl.rs` (5,237 LOC) into `src/repl/` per the
signed-off cut (`design/int/repl-decomposition.md`):

- `repl/mod.rs` (~1,050) — dispatch + prompt/banner/line-editor + input classification + the
  shared bottom-layer toolbox (§1.5 resolution glue + referer scan), the shared externals as
  `pub(crate) use` re-exports, and a shared `#[cfg(test)] mod test_support` (Principle 7 —
  dedups ~275 lines of fq test helpers the three-way split would otherwise mirror).
- `repl/format.rs` (~1,900) — the `_doc` producer formatter family (§1.2) + layout subfamily.
- `repl/search.rs` (~730) — the `/search` UI subsystem (§1.1).
- `repl/commands.rs` (~1,650) — the `handle_*` battery (§1.3).

The mandatory `fq_arg_tests` three-way split (§2) is done: FORMAT cells → `fq_arg_format_tests`
(format.rs), COMMANDS cells → `fq_arg_commands_tests` (commands.rs), SEARCH cell →
`fq_arg_search_tests` (search.rs); the two `lookup_with_prelude_fallback` §8.8.1 cells → a
`prelude_fallback_tests` mod beside their subject in mod.rs; `styling_colour_on_tests` also
split (the two search-row cells → `styling_search_row_tests` in search.rs).

**Behaviour-invariant, verified:** golden REPL e2e byte-identical, `golden_clif_w0b` 5/5,
baseline unchanged at **7 RED** (no new failures, no flips — 2,494 passed / 7 failed / 1
skipped, identical to pre-move); zero movement on any library crate's `public-api.txt`
(src/-only); `cargo check --tests` + clippy clean (no new lints). `int.md §3.3` +
`src/CLAUDE.md` module maps updated same change-set (rides 0607's currency pass).

**Budget residual → FIXME 0627 (`target: /design`).** The §1.6 budget is infeasible: it sums
to ~4,530 lines but the source+overhead is ~5,320, so `format.rs`/`commands.rs` exceed ~1,500
regardless, and the pre-authorised layout valve only relocates ~250 lines between the two
heavy files (valve ON → format 1,653 / commands 1,894). Landed **valve OFF** (§1.2 default).
A finer cut is a `/design` call — filed 0627.

**Next skills:** `/review` (int) — review the change-set against the cut; `/design` (int) —
action 0627 (finer cut vs higher budget); `/sprint` — 0606 deleted, budget carried by 0627.

## Waves (Phase 4)

**Constraint (binding).** Worktree isolation is broken → **source-touching work is
SERIAL** (one editor at a time). The waves below are logical groupings on a **pinned
linear execution order**; read-only / test-authoring / design-only / `/review` /
`/audit` steps overlap freely. `/arch` §8 pinned the per-chain constraints; this is their
linearisation. Every `/dev` wave is followed by a narrow `/review`. **Only W0 moves a
library baseline** (the `cranelisp-types` carrier fields + R-2 builder already regen'd;
W0 adds the schema bump) — W1–W3 and the src/ track are zero-public-API.

### Stage 1 — QA-first (ONE `/testing` dispatch, sprint-wide) — FIRST
`/testing` authors the full failing e2e/unit set from `PLAN.md §S110` (buckets A–J:
0583 W0/kind-flip/hard-miss, 0585 if/match/vec, 0590 tightening + FV-13/14 fence, R16/R17
incl. the RD-3 `(let [r (add2 3 4)] r)` false-positive fence, 0605 recursive-enum gate +
SG-2 infra, 0604 twin-guards-stay-green, the already-committed vec-assoc/C-4 REDs verified,
R-2 invariance). Author the S109 AL-3/AL-4/private-member diagnostic rows (D-1) **before**
the 0609 shim deletion. Failing-not-ignored. Verify-first rows checked. Populates the
backend unit-harness fixture sidecars (the W0/KC-W0-6 pin) so W1 doesn't red the backend
unit suite.

### Stage 2 — per-crate D/D/R (PINNED ORDER; serial on source)

**The dependency backbone:** `W0` gates the entire backend chain (W1–W3 read the carriers)
and the R16/R17 impl; `0611` (arch ratifies the R16/R17 carrier) gates the R16/R17 impl;
`0606` (repl.rs decomposition) precedes `0608` (over-budget batch). Everything else is
order-flexible within the serial spine.

- **W0 — producer** (`/dev`, coordinated typecheck + types + backend-harness). Carrier
  fields (`resolved_targets` sidecar + `MonoExpr::{Var,Apply}.resolved_target` `#[serde(default)]`)
  + REQUIRED `from_expr` param + typecheck population at the resolution chokepoints for all
  statically-resolved kinds + **W0.b totalization** (relocate `lenient_mono_from_expr` beside
  `from_expr` in `cranelisp-types`; synthetic bodies get `resolved_ctor` at synthesis) +
  **`CACHE_SCHEMA_VERSION` 18→19** + R-2 caller wiring (typecheck `adt.rs` → `build_adt_entries`)
  + backend unit-harness fixture-sidecar population. Behaviour-invariant (suite green, CLIF
  byte-identity across the six lenient entry classes). → `/review`. **GATES the backend chain.**
**W0-completion front (all BEFORE W1 — re-pinned after the W0 review's 2 Blockers, `7c943300`):**
- **W0.1 — producer top-up (B1 / FIXME 0616, `/dev` typecheck).** The W0 producer
  `record_resolved_target` is a SECOND narrow probe that misses three legs — fix by
  **capturing at the resolving seams instead** (Principle 24, not a third probe): an
  **`Apply`-span writer** at the dispatch-selection seams (`traits/monomorphise.rs`,
  `infer.rs`, `program/register.rs`, `mono_collect.rs`) so trait / sig-dispatch / auto-curry /
  operator calls carry `resolved_target` (today `MonoExpr::Apply.resolved_target` is
  structurally always `None`); **self-recursion** capture (the env-shadow gate must not skip
  the self-edge the backend keys via `resolve_got_target`); **dotted `Type.member`** capture
  (`resolve_dotted_member_entry`). Consolidate the `infer_var` triple-probe into one (the
  Important mirror). Same schema-19 window; one unit pin per leg. → `/review`.
- **W0.1b — cross-module storage-module fix (`/arch` ruled `b48902ab`; `/dev` coordinated
  types+typecheck+int, before W1).** The W0.1 review + arch completeness sweep found the
  producer records the CALLER's module, not the STORAGE module, on three legs — masked
  today by the backend global scan, hard-fails at W1's keyed read (Rev-2: no discovering
  gaps via backend misses). Fix per `backend-keyed-consumer.md §1.1.1`: (i) **trait-method**
  — `ModuleEntry::TraitImpl.impl_module` + `ResolvedCall::TraitMethod.impl_module` (both
  REQUIRED, no serde default, schema-19 window, cross-crate atomic); `dispatch_target_fq`
  reads it (also repairs the S101 reverse-index for cross-module trait calls); (ii)
  **AutoCurry plain leg** — transport the callee Var's recorded carrier through
  `pending_auto_curry`; (iii) **fn-value mono rewrite** (`mono_collect.rs:79-88`) — sidecar
  insert at the Var rename (else the 0585 guard hard-fails post-W2). Cascade: `into_concrete`,
  `src/repl.rs::impl_entry` fixture, types baseline regen. One unit pin per leg;
  behaviour-invariant (13-RED baseline holds). → `/review`.
- **W0.2 — harnesses (`/testing`, before W1).** **KC-W0-2** golden-CLIF byte-identity harness
  (the gate that makes the W0.b flip shippable) + **KC-W0-6** backend unit-harness
  fixture-sidecar population (else the backend unit suite reds at W1). tests/ + backend-src;
  serialize builds with the source waves.
- **W0.b flip (`/dev`, before W1, gated on KC-W0-2).** The FULL totalization deferred within
  W0 (`41fab350`): backend `lib.rs` view-selection hard-error arm + typecheck populating
  `codegen_view` for ALL codegen-reached entries (ctors/accessors) + synthetic
  `resolved_ctor`-at-synthesis. Lenient-built bodies (full reference-kind spectrum) get empty
  sidecars today, so W1's flipped sites would hard-miss them and Rev-2 forbids the per-body
  hybrid — **hence before W1, NOT W3** (B2 / FIXME 0617). `lenient_from_expr` already
  relocated → reduces to a backend-`lib.rs` + typecheck-view-population edit. → `/review`.

- **W1 — backend call seam** (`/dev` backend, S1–S9). `resolved_target` → `entry_at` keyed
  read; kind arms off the entry; ctor-`Apply` included. → `/review`.
- **W2 — backend value seam + 0585 guard + vec-assoc fix** (`/dev` backend, S10–S18).
  Value/Var refs read the carrier; the slot-less-template value read hard-`CodegenError`s
  (the 0585 loud backstop); **vec-assoc UAF ×2 fix rides here** (`heap.rs`/`apply.rs` open —
  RC premature-free). → `/review`.
- **W3 — backend delete + residue** (`/dev` backend, S19–S24). **Depends on the W0-completion
  front (W0.1 + W0.b) landing.** Resolve the outside-`from_expr` view-builder residual
  (subsumed by W0.b), then delete `resolve_driven` + `resolve_chain` + the
  `symbol_tables.iter()` scan + all ten entry points + `lookup_constructor`. **W3 grep gate:
  zero `resolve_*` in backend** (structural acceptance, `/review` + audit). → `/review`.
- **W-TC — 0590 resolver convergence** (`/dev` typecheck; after W0 on the serial typecheck
  chain). Blast-radius scout FIRST (the never-error `Named`-fabrication deletion), then the
  `TypeExprCtx` single-source collapse; FV-13/FV-14 fence holds. → `/review`.
- **W-RD — R16/R17 error quality + the 0585 die-leg typecheck close** (`/arch` ratifies 0611
  carrier shape → `/dev` coordinated typecheck + int). Dispatch-outcome signal → §3.11 clean
  message; RD-3 false-positive fence. **COUPLED IN (W2 finding):** the 0585 die legs
  (VP-3/4/5) need typecheck's §3.11 finalization gate (`find_ambiguous_value_position`) to fire
  for a **top-level polymorphic value** (currently skipped) so `(if c gcount gother)` dies
  check-side with the `"ambiguous"` §3.11 message — the backend backstop landed W2 is the
  loud fallback, but the neg tests assert the check-side message. Same `finalize.rs` §3.11
  gate as R16/R17 → land together. → `/review`.
- **W-604 — index-feed write-race isolation** (`/dev` int; must-have, schedule early in the
  int/src spine). The ≥25× `CRANELISP_MODULE_TRACE=1` sweep **LOCATES the residual writer
  first** (prime suspect: the shared-cache §25.5 channel per the corrected attribution), THEN
  the isolation fix + unit pin at the true write seam. Twin guards stay green. → `/review`.
- **W-SRC — src/ hygiene chain** (`/dev` src/, serial): **0606** repl.rs decomposition
  (mechanical move, cut signed off) → **0608** over-budget batch worst-first + narrative
  relocation → **0609** DELETE the phantom shim (`/qa` ruled UNREACHABLE; D-3 propagate the
  abs hard error to make it structural) → **0610** hygiene (gitignore `agent_trace.txt`/`user.cl`
  + refresh `lib.rs` comments) → **C-4** multi-arity-main fix (int batch path) + R-2 `bootstrap.rs`
  caller wiring. Each step → `/review`. `int.md` map update rides 0606's move (0607 largely
  landed Phase 3).
- **W-GATE — stdlib-compile smoke gate** (`/testing`; tests/ only, parallel-safe lane).
  Recursive-public-module enum + per-module subprocess loop + aggregated report; SG-2
  `agent_flag` build-interleave infra fix rides it.

**Wave gate (before each advance):** scan `design/arch/fixmes/` for `target: /skill-in-wave`
+ `status: open`; any match blocks. **Audit dispatch:** `/audit` on `cranelisp-backend` +
the resolution seam (read-only) in the Phase 6/7 window, ideally **post-W3** so it assesses
the end-state and its boundary lens verifies the grep-zero (`/arch` §7).

## Dispatch log

| Wave | Agent | Surface | Model | Effort | Non-default reason |
|---|---|---|---|---|---|
| P2 | /arch | S110 broad scope review | (shim §II.3) | (shim) | — SIGN-OFF w/ 4 pinned revisions; type-axis mostly-closed finding |
| P3 | /arch | backend-keyed-consumer.md + Principle 24 + R-2 builder | (shim §II.3) | (shim) | — `8170ea45`+`accde23c`: S1–S24 inventory, W3 residual ruled, R-2 landed |
| P3 | /design (typecheck) | 0590 convergence + R16/R17 signal | (shim §II.3) | (shim) | — `99d6996f`: `TypeExprCtx` collapse; FIXME 0611 filed |
| P3 | /design (int) | 0604 isolation + 0607 currency + 0606 cut | (shim §II.3) | (shim) | — `061c54a2`: 0604 attribution CORRECTED (cache channel, not live-write) |
| P3 | /qa | sprint-wide PLAN §S110 (exit gate) | (shim §II.3) | (shim) | — `ffdaa4b9`: buckets A–J; 0609 ruled UNREACHABLE→delete; 0605 recursive-enum |
| P3 | /spec | §3.5.5 polymorphism-boundary sidenote (0612) | (shim §II.3) | (shim) | — `41d8e32b`: monomorphic-`let` normative + movable; hedge retired; capability parked |
| P5-S1 | /testing | sprint-wide QA-first failing tests (PLAN §S110) | (shim §II.3) | (shim) | — `c31b6050`: 13 REDs RED-for-right-reason, no regressions; SG-1 `derive` gate catch |
| P5-S1 | /qa | SG-1/SG-2 attribution | (shim §II.3) | (shim) | — `9ae05c2a`: SG-1 = REAL layered defect (0613 /dev quasiquote-not-desugared + 0614 /stdlib helper-violation); SG-2 = build-artifact race (0615 /testing) |
| W0 | /dev | 0583 producer (types+typecheck+backend) | (shim §II.3) | (shim) | — `41fab350`: carriers+`from_expr`+F1 producer+cache 18→19+R-2 typecheck half+lenient relocation; baseline holds 13 REDs; W0.b totalization DEFERRED |
| W0 rev | /review | W0 producer change-set | (shim §II.3) | (shim) | — `7c943300`: **2 Blockers** — B1/0616 producer misses Apply/self-rec/dotted legs; B2/0617 W0.b flip must precede W1 |
| W0.1 | /dev | producer top-up (0616, typecheck) | (shim §II.3) | (shim) | — `635f364b`: 3 legs captured at resolving seams + triple-probe consolidated (Resolve-once); baseline holds; flagged cross-module trait-method module gap → /arch |
| W0.1 rule | /arch | cross-module storage-module ruling | (shim §II.3) | (shim) | — `b48902ab`: trait bodies live in impl-WRITER's module (D45 amended); `impl_module` carrier; completeness sweep found +2 gaps (AutoCurry, fn-value rewrite); W1 blocked until W0.1b |
| W0.1b | /dev | cross-module storage fix (types+tc+int) | (shim §II.3) | (shim) | — `144828d1`: `TraitImpl.impl_module` + `ResolvedCall::TraitMethod.impl_module` (schema-19 window) + AutoCurry transport + mono-rewrite sidecar; baseline holds; 6 producer pins |
| prod rev | /review | producer W0.1+W0.1b | (shim §II.3) | (shim) | — `8a72d320`: **GO, 0 Blockers** — storage-module correct all cross-module shapes; deviation sound; consolidation clean. Findings 0618 (/arch doc) + 0619 (/dev; item 1 Important) |
| W0.2 | /testing | KC-W0-2 golden-CLIF gate | (shim §II.3) | (shim) | — `f5d0197f`: 5 goldens byte-verbatim (class-06 backend-unit-only); KC-W0-6 reds-first; gate for W0.b |
| W0.b | /dev | totalization flip (typecheck+backend) | (shim §II.3) | (shim) | — `7e8972c3`: typecheck sole mono-view producer + backend hard-error arm; **golden 5/5 byte-identical**; KC-W0-6 helper + 0619 items 1/3/4; ownership-universe pin (→/arch note); baseline holds. **W0 FRONT CLOSED** |
| W1 | /dev | backend call seam (S1–S9) | (shim §II.3) | (shim) | — **BLOCKED, not landed** (`c1098c3c` note+FIXME only): golden byte-identical but member-aliased carrier records alias not canonical key → FIXME 0620 (/arch); W1 backend STASHED |
| W1 rule | /arch | 0620 member-alias carrier + producer re-sweep | (shim §II.3) | (shim) | — `dd759afc`: **class CLOSED** — walk surfaces `Resolved.storage_key`/`storage_fq()` (uniform, cures renamed-imports too); 19-row recorder-grounded table + carrier value-source rule (/review-enforced); types half landed |
| W1 rd | /dev | W1 re-deploy (recorder flip + backend) | (shim §II.3) | (shim) | — `86038e27`: `storage_fq()` recorder flip + stash pop + S3/S4 ctor keyed + 24 fixtures; golden 5/5; **13-RED baseline restored, W1 LANDED**, zero regressions |
| W2 | /dev | value seam + 0585 backstop + vec-assoc (S10–S18) | (shim §II.3) | (shim) | — `369c226c`: value seam resolver-free; **vec-assoc UAF root-caused+fixed+behaviorally-verified** (VA-1/2 GREEN, VA-3 pin, VA-4 fence); 0585 backend backstop landed. Baseline **13→11**. **VP-3/4/5 owe a typecheck §3.11.1 leg** (couples R16/R17) |
| W2 rev | /review | W2 change-set | (shim §II.3) | (shim) | — `143d6fb4`: **CLEAN for W3**; but vec-assoc fix is NARROW — sibling UAFs live (let/match COW-return), root = ownership `transfer.rs:590` Fresh-default for summary-less COW → typecheck class-fix owed (route /arch) |
| W3 | /dev | delete resolver + grep gate | (shim §II.3) | (shim) | — **BLOCKED** (`f6f88152` note+FIXME): staged deletion green in isolation but cross-module mono `pattern_ctors` hard-miss → FIXME 0622 (/arch); W3 backend STASHED |
| W3 rule | /arch | 0622 + exhaustive producer sweep | (shim §II.3) | (shim) | — `4d7aee66`: **4th axis found+closed** = MAP-INSTANCE (read enclosing vs per-instance map); §1.1.3 3×9 matrix; fix = "read the right map" (3 edits); +1 sibling (test-fn roots). **Producer space CLOSED** |
| W3 rd | /dev | W3 re-deploy (0622 fix + deletion) | (shim §II.3) | (shim) | — `4c899dd9`+`be06f6cb`: read-the-right-map + stash pop; **grep-zero (−993 LOC), golden 5/5, 11-RED restored**. **0583 BACKEND HALF COMPLETE** |
| P5 | /arch | vec-assoc ownership + 0611 ratify (design-only) | (shim §II.3) | (shim) | — `5d7970fe`: vec-assoc = 3-layer ownership root (MayAliasOf + dead-in-prod declared facts) **→ CARRY S111** (§3.7, schema 19→20); 0611 carrier (A) RATIFIED (`CheckResult.unresolved_dispatch`, no types edit); FIXMEs 0623/0624 |
| W-TC | /dev | 0590 four-resolver convergence (typecheck) | (shim §II.3) | (shim) | — `5ed07d60`: 4 mirrors → one `TypeExprCtx`; TX-5 GREEN, FV-13/14 fence holds; TX-1 test was ill-formed (capital `Self`) → FIXME 0625. Baseline 11→10. Zero pub-API |
| P5 | /testing | vec-assoc sibling repros + 0625 | (shim §II.3) | (shim) | — `2c038960`: 4 sibling UAF guards (let/match × REPL/`--link`) RED-for-right-reason (carry trigger, → §3.7); TX-1 `Self`→`self` GREEN, 0625 deleted. Baseline 10→13 |
| W-RD | /dev | R16/R17 + 0585 die-leg (typecheck+int) | (shim §II.3) | (shim) | — `91b8b12f`: one §3.11 finalize gate, 2 consumers (tc body + int entry/eval) + top-level-poly die-leg; **5 flips (R16/R17 + VP-3/4/5), baseline 13→8**; RD-3 fence + rows 13–15 hold; golden 5/5; no schema bump. 0624→/design |
| 0604 | /dev (int) | index-feed write-race | (shim §II.3) | (shim) | — `c39e3db0`: **RE-SCOPED** — index feed PROVEN inert under recipe (0× --run vs 39× REPL); writer is FOREGROUND compile path, quiet in this env → carry S111 (/qa re-attrib). In-mem isolation hardening landed; §25.5 severance → FIXME 0626. NOT closed |
| C-4 | /dev (int) | multi-arity-main investigation | (shim §II.3) | (shim) | — `94038b09`: **RE-ATTRIBUTED** — int seam correct; root is typecheck finalize pass-ordering (main spuriously Polymorphic). No int change |
| C-4 fix | /dev (typecheck) | pass-ordering fix | (shim §II.3) | (shim) | — `303df28a`: scoped `regeneralize_only_polymorphic` after overload drain (collapses spurious-poly main, no mono-root demotion); mode-uniform exit 7. Baseline 8→7 |
| tc-rev | /review | typecheck chain (0590+W-RD+C-4) | (shim §II.3) | (shim) | — `939bda93`: **2 Blockers** — finalize.rs gate/drain ordering: B1 wrong-reject (overload-in-let) + B2 wrong-accept (spec-MUST bypass); duty-split fix direction; I2 = 0349 3rd instance→/design |
| P5 | /testing | B1/B2 repros + C-4 retag | (shim §II.3) | (shim) | — `4840d8c7`: 2 Blocker guards RED-for-right-reason (both mode-divergent); C-4 retagged wrong-reject. Baseline 7→9 |
| B1/B2 | /dev (typecheck) | finalize duty-split | (shim §II.3) | (shim) | — `8c0fec36`: `AmbiguityScanPhase` — §5.1.2 leg pre-drain, §3.11.1 scan post-drain; SigDispatch exemption; I1 fixed. B1/B2 GREEN mode-uniform, all must-holds hold, golden 5/5. **Baseline 9→7** |
| tc-rerev | /review | duty-split re-review | (shim §II.3) | (shim) | — `6efa3b05`: **CLEAN, 0 Blockers** — partition gap disproven (multi-arity gets full scan pre-drain). R1 (pre-existing safe-dir wrong-reject 1-arity-up = 0349/I2)→S111; M1/M2 minor. **TYPECHECK CHAIN CLOSED** |
| W2/W-RD rule | /arch | vec-assoc ownership class + 0611 carrier | (shim §II.3) | (shim) | — spine §3.7: 3-layer root cause (ResultMode gap + false COW `Fresh` + facts unreachable via prelude); `MayAliasOf` + reachability ruled, schema 19→20, **CARRY S111** (siblings = the trigger); recognizer re-scoped not deleted; 0611 RATIFIED-(A) typecheck-local + deleted; W-RD unblocked; FIXMEs 0623 (/qa) + 0624 (/design tc) |
| W-SRC 0627 rule | /design (int) | repl line-budget shortfall | (shim §II.3) | (shim) | — `70c0df73`: budget infeasible (source ~5,320 > budget ~4,530); ruled **(A)** split `format.rs` on the value-vs-type seam + ratify `commands.rs` whole ≤1,700 (B-split rejected, fragments §1.5 helpers); binding A-cut in §1.6.1; 0627 deleted |
| W-SRC 0627 cut | /dev (int) | format.rs A-split re-cut | (shim §II.3) | (shim) | — `1e87242e`: mechanical behaviour-invariant split → `format.rs` 1,093 + `format_type.rs` 828 (both <1,500); golden byte-identical, baseline 7 RED, zero pub-API; one min visibility widen (private→pub(crate) for a cross-file call). int.md §3.3 staleness → folds into 0607 |
| W-SRC 0608 | /dev (src) | over-budget function batch | (shim §II.3) | (shim) | — `cf3e4379`: 6 worst fns decomposed on existing phase seams (`run` 394→85 etc.); **4th param-cap violator found** (assessment named 3) → all ≤8 via role-named context structs; no stale sprint-history to relocate (0607 clean); baseline 7 RED, golden green, zero pub-API |
| W-SRC 0609 rule | /qa | phantom-shim reachability | (shim §II.3) | (shim) | — read-only verdict: shim **DEAD** (0571 unconditional abs-gap + Pass-1 recognition = privacy gate foreclose every route; `Type`/`MacroInMem` arms have zero constructors); FIXME's "delete helpers too" **WRONG** — `find_named_var_span*` live via 0571 arm. Delete shim-fn only + land latent-coupling comment. Rec: small /testing pin for the privacy-diagnostic seam (S111) |
| W-SRC 0609+0610 | /dev (src) | S87 residue + repo hygiene | (shim §II.3) | (shim) | — `96c7903a`+`bd41fb13`: shim-fn deleted (helpers kept, verdict executed) + 3 stale-doc fixes + coupling comment; 2 dead accessors deleted; `allow(dead_code)` swept (8 items deleted, 1 stale allow removed, rest justified test-only); `extra_jit_symbols` vestige dropped (6 sites); unwrap→`unreachable!` w/ invariant; `.gitignore` agent_trace.txt (user.cl already ignored) + `lib.rs` comments refreshed. Baseline 7 RED, zero pub-API |
| 0619 item 2 | /dev (typecheck) | carrier self-recursion carve-out | (shim §II.3) | (shim) | — `316bee97`: variant (i) provenance gate (frame-index for nested let/fn shadow; `current_defn` suppression for param-name collision); type-checking unchanged (carrier-value gate only); Part A verified backend landmine comments present at BOTH seams (apply.rs+literals.rs, name 0619). 3 failing-first pins, baseline 7 RED, zero pub-API. **0583 producer precision fully closed; 0619 deleted** |
| W-SRC sched | /sprint | 0621 callees-alias deferral | — | — | — `callees` records alias `Resolved.fq` not `storage_fq()`; benign until session-transaction reverse index goes live (not yet); fix needs a schema bump → **DEFERRED S111** to ride the vec-assoc 19→20 window (one coordinated bump). Trigger preserved |

## Notes

- **Phase 1 (2026-07-15):** scope drafted between sprints (S109 closed, archived). The
  S110 centrepiece (0583) is a **standing user directive** (S109 P5) — the backend runs a
  full name resolver instead of consuming FQ symbols/types from typecheck, the root of a
  mirror class that recurred 3× in S109. Two S109-close carries are non-negotiable S110
  (0605 process gate, 0604 write-race, both user-ruled). **Gates RESOLVED with user
  2026-07-15:** (a) breadth = **BROAD** — centrepiece + src/-audit-debt drain
  (R-1/R-3/R-4/R-5/R-6 → FIXMEs 0606–0610); (b) all three adjacent carries **IN**
  (vec-assoc UAF, R16/R17, C-4); (c) audit **ALL SIX ACCEPTED** (R-2 folds into 0583).
  Scope settled → advanced to Phase 2. **Phase 2 next:** `/arch` reviews the broad scope
  for coherence + the 0583 phasing (reference-kind wave sequence, symbol vs type axis),
  public-API impact (the `cranelisp-types` ADT-entry builder + any `FQTypeName` mono-view
  carrier + cache-schema bump), interim-architecture risk (Principle 8 — the phased
  delete of `resolve_driven` must not leave a half-resolver), and confirms the audit
  rotation pulls backend forward.
- **Phase 2 (2026-07-15):** `/arch` **SIGN-OFF with 4 pinned revisions** (all
  incorporated into §"Architecture review"). Two review findings reshape 0583: (F1) the
  FQ transport half-exists — typecheck already records `FQSymbol` at the `infer_var`
  chokepoint (S101 `callees` feed), so the initiative is a recording change, not new
  resolution logic; (F2/Rev-1) the type axis is ALREADY closed except ctor construction
  (schema/tag/drop-glue/heap all key on `FQTypeName`), which folds into the symbol-axis
  waves — SHRINKS the work. Pinned: one span-keyed carrier (`resolved_targets` sidecar +
  `MonoExpr::{Var,Apply}.resolved_target`), 4-wave plan (W0 producer + `CACHE_SCHEMA_VERSION`
  18→19 → W1 call seam → W2 value seam + 0585 guard → W3 delete `resolve_driven`);
  Rev-2 = NO soft fallback ever (per-wave REJECT criterion); **new Principle 24 "Resolve
  once"** authored Phase 3 / ratified Phase 7; R-2 builder shape pinned (`AdtCtorSpec` +
  `build_adt_entries`); 0585 guard = W2's hard `CodegenError` (no new machinery); audit
  rotation confirmed (backend, ideally post-W3). Named W3 risk: view-builders outside the
  `from_expr` path (`lenient_mono_from_expr`, `match_codegen.rs:263`) get a Phase-3 design
  subsection. Serial-chain ordering pinned for Phase 4 (§8). No types change-set landed in
  Phase 2 (review-only). Advanced to Phase 3.
- **Phase 3 (2026-07-15):** three design agents ran in parallel on disjoint surfaces,
  all committed to main (shared-tree discipline honoured — each staged only its own files).
  - **`/arch`** (`8170ea45` R-2 builder + `accde23c` design/principle/BC): `design/arch/
    backend-keyed-consumer.md` (one-carrier contract, exhaustive **S1–S24** per-site
    inventory, 4 wave briefs, W3 residual RULED = typecheck sole mono-view producer via
    W0.b totalization → deletes the synthetic-body fallback); **Principle 24 "Resolve
    once"** + 4 import blocks + BC §3 invariant 10 + §2 producer obligation; R-2
    `AdtCtorSpec`/`build_adt_entries` landed (4 unit tests, public-api +16 additive, cache
    NEUTRAL); W0 pinned not executed (`CACHE_SCHEMA_VERSION` 18→19 rides the Phase-5
    producer change-set). **W1 pin for `/dev`:** the backend unit-test harness must
    populate fixture sidecars or W1 reds the whole backend unit suite.
  - **`/design (typecheck)`** (`99d6996f`): 0590 converges the four resolvers onto
    `resolve_type_expr` via one `TypeExprCtx` (typecheck-internal, zero public-API; the
    never-error `Named`-fabrication arms delete → behaviour-tightening for a `/qa` matrix +
    blast-radius scout, FV-13/FV-14 the fence); R16/R17 signal grounded in dispatch
    OUTCOME not surface-type → **FIXME 0611** to `/arch`.
  - **`/design (int)`** (`061c54a2`): **0604 attribution CORRECTED** — the mutate-live
    seam was S91-cured (`9ba2ca91`); the surviving leak is the shared-cache §25.5 write
    channel (`write_index_meta` → `record_source_hash`/`record_compiled`), consumed
    verbatim by the foreground import (the `bit-and`-only per-module fingerprint fits a
    cache-artifact race). Isolation contract severs it; ≥25× trace sweep must LOCATE the
    residual writer before `/dev` patches. **Action owed:** route the correction to `/qa`
    (owns `tests/plan/s109-attribution-index-feed-race.md §2`) + fold into the Phase-5
    `/dev` brief (target the cache channel, NOT the cured `index_branch_c` live-write). Also
    delivered: 0607 currency pass (`int.md` as-built + surgical `agent.md §2.2` fix + 18
    doc banners + doc-index) and 0606 repl.rs cut sign-off (search/format/commands/residual,
    precise boundaries; mechanical move is Phase-5 `/dev`).
  - **`/qa`** (`ffdaa4b9`): `PLAN.md §S110` buckets A–J + `risks.md` S110 read. **0604
    attribution correction LANDED** in the doc `/qa` owns (§2 now names the cache channel;
    `class=shared-state-write-race` vocab added). Refinements: 0605 needs **recursive**
    public-module enum (top-level-only would miss `num.bits` itself) + one enumerating test
    with a per-module subprocess loop; **0609 ruled UNREACHABLE → DELETE the shim** (D-3:
    propagate the abs hard error to make it structural); vec-assoc + C-4 repros **already
    discharged** as committed REDs. **Phase-3 exit gate CONFIRMED.**
- **Phase 4 (2026-07-15):** wave org written (§Waves). Serial-source spine with the
  dependency backbone (W0 gates the backend chain + R16/R17; 0611 gates R16/R17 impl; 0606
  before 0608). Audit rotation CONFIRMED = `cranelisp-backend` + resolution seam, post-W3.
  Dispatch log seeded with the P2/P3 rows. **Held at the Phase-4→5 boundary per the "plan
  the sprint" ask — the build (Phase 5: QA-first `/testing`, then the per-crate D/D/R
  cycles) awaits the user's go.** Planning arc (Phases 1–4) complete: scoped, arch-signed-off,
  designed (4 design commits on main incl. Principle 24 + R-2 builder), test-planned, waved.
- **Phase 5 START (2026-07-15, user go):** Status → LANGUAGE (ACTIVE). **Stage 1 (QA-first)
  dispatched** — one sprint-wide `/testing` invocation authoring the failing e2e set from
  `PLAN §S110` (buckets A–J), failing-not-ignored, the gate before any consuming `/dev`
  wave. On its green-for-right-reason return, Stage 2 begins on the serial spine, W0 first.
- **Phase 5 — CENTREPIECE COMPLETE (2026-07-16):** the 0583 backend-half landed across W0→W3
  (grep-zero backend, −993 LOC, `4c899dd9`+`be06f6cb`), the typecheck chain closed
  (0590/W-RD/C-4 + the finalize duty-split, `8c0fec36`/`6efa3b05`), and the **producer
  precision is now fully closed** — all four axes (key values 0616, carrier value 0620,
  map instance 0622) plus the last review residue (0619 item 2, `316bee97`). Baseline **7 RED**,
  all carries (4 vec-assoc siblings §3.7, ownership_reuse/0528, deftype_ctor_trailing/S107,
  SG-1 derive/0613). Centrepiece residue disposition: **0618** (/arch interfaces narrative) +
  **0624** (/design tc return-poly §5) + **0626** (/design int cache severance) = doc-currency,
  in flight; **0621** (callees alias) DEFERRED S111 (rides the vec-assoc schema-20 bump).
- **Phase 5 — src-audit HYGIENE DRAIN COMPLETE (2026-07-16):** the broad-scope debt drain
  (R-1/R-4/R-5/R-6) landed behaviour-invariant, baseline 7 RED throughout, zero library
  pub-API movement: **0606**+**0627** repl god-file → 5 cohesive files (5,237 LOC → worst 1,645,
  ratified; `3944a4bc`/`70c0df73`/`1e87242e`), **0608** over-budget batch (6 fns + 4 param-cap
  structs, `cf3e4379`), **0609** S87 residue + DEAD phantom-shim delete (`/qa`-ruled;
  `96c7903a`), **0610** repo/comment hygiene (`bd41fb13`). Remaining src-track tail: **C-4**
  bootstrap.rs R-2 caller wiring (folds with any remaining W-SRC), **0607** int-doc currency
  (absorbs the int.md §3.3 five-file flag). **Next:** finish doc currency (0607/0618/0624/0626),
  then Phase 6 (user-proxy assessment + `/audit` on `cranelisp-backend` verifying grep-zero).
- **S111 carries (recorded):** 4 vec-assoc COW siblings + ownership §3.7 fix (schema 19→20,
  FIXME 0623 matrix), **0621** callees-alias (rides that bump), **0604** index-race
  re-attribution, **0613**/**0614**/**0615** SG-attribution catches (0613 quasiquote wants a
  /spec boundary confirmation — the "legal wherever an expression is legal" default), 0590
  R1/I2 (0349 3rd instance), the /qa privacy-diagnostic e2e pin.
