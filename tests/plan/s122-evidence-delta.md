# S122 evidence allocation

Owner: QA. Purpose: give design and test/dev the conditions needed to deliver the approved known-issue closure and REPL-agent eval outcome. Authority: [scope](../../sprints/archive/sprint-122.md), the S122 architecture review (Git history), existing requirements cited below. Status: **Phase 6a. QA's final Phase-5 adequacy is recorded ([K4 record](#final-test-visit-k4--record-and-phase-5-adequacy-2026-09-30)). On 2026-09-30 the user approved the Phase-5 checkpoint (commit `88bbbd12`), the Phase 5 → 6a transition and the [Phase-5 checkpoint carries](#phase-5-checkpoint-carries-approved-2026-09-30). This is not acceptance of whole-compiler memory safety: ACT-1030 is an open, observed use-after-free.** The [acceptance reconciliation](#phase-5-acceptance-reconciliation-2026-09-27), with the [final disposition](#final-disposition-proposal-2026-09-30) the user approved on 2026-09-30, is the current disposition. The sections after it, including the Phase-3 open conditions, are dated evidence; a later dated judgment supersedes an earlier pending status.

## Phase 5 acceptance reconciliation (2026-09-27)

**Basis (updated 2026-09-30, K4).** Checkpoint `e4062202` plus the
uncommitted tree that the
[K4 record](#final-test-visit-k4--record-and-phase-5-adequacy-2026-09-30)
identifies: tracked diff `2ee0d8f3…`, untracked list `c00226be…`. The full
suite, the agent lane, the checkers and both replays ran on that tree. QA read
their logs and ran no probe or Cargo command.

**Judgment: Phase 5's evidence is adequate for the approved scope.** The
user approved the [final disposition](#final-disposition-proposal-2026-09-30)
and then the Phase-5 checkpoint on 2026-09-30. Every step of the
[final test visit](#final-test-visit-k4--settled-delta-2026-09-30) passed its
gate. The four memory-unsafe corrections approved on 2026-09-30 are adequate,
and their filings are deleted. The corrections and the deletions are committed
together in the Phase-5 checkpoint `88bbbd12`:
- ACT-0974, the extern entry convention;
- ACT-1021, the tail-call branch forward, with ACT-1023 folded in;
- ACT-1024, the in-place COW on a frame-owned `Var`;
- ACT-1027, the match seam's COW exception.

The [K4 record](#final-test-visit-k4--record-and-phase-5-adequacy-2026-09-30)
holds the checkpoint evidence; the
[checkpoint carries](#phase-5-checkpoint-carries-approved-2026-09-30) hold
the user's decisions on its residuals.
K1 is adequate ([K1 adequacy](#k1--bounded-adequacy-2026-09-30)).
A carried item keeps its filing, its measured observation and its named
falsifier as the record; its RED is the carried work's first act, as for
ACT-1015–ACT-1017.

### Delivered outcomes

| Outcome | State | Evidence and limit |
|---|---|---|
| Generic replacement; public IO | Delivered | Q1 and Q3 REDs pass in the full run |
| Recovery; `/mem` | Delivered | Q2 uses the D1 private witness (plant RED, restored GREEN); no public trigger, as approved 2026-09-10. `/mem` Q6 went RED to GREEN. ACT-0958 was satisfied and is retired (2026-09-30) |
| Macro-turn ownership | Delivered | The Q4 pair balances. Q5 matched 1143 to 46; the 46 stay an unclassified diagnostic, not a gate |
| Language claims | Delivered | Q10 cases pass; 0815's failure is not reproduced |
| Convergence | Delivered | Q1 REPL-turn demand replay is in source. Q7 reload demand replay is retired, together with FIXME 0553 ([Q7](#q7-reload-demand-replay--retired-2026-09-29)). 0789, 0898 and 0906 are in source |
| Corrections added in Phase 5 | Delivered | CD-1, F1, alias-only import, IO notice, FT, LD/LB/LP, DB-1, R1-V, LD-9, P-1, RR-1, BN-1, IR-1, AD-6, F2, G-3, G-7, ACT-0999, ACT-1000, ACT-1001 P-1 and ACT-1002, each with its adequacy section below |
| Shared test runner (`--test`, `/run-tests`, `/run-all-tests`) | Delivered | [Runner adequacy](#shared-test-runner--final-adequacy-2026-09-28). The user confirmed the delivered public diff on 2026-09-28 |
| Shared document checker (D7) | Delivered | 0 findings at each S122 check |
| REPL-agent eval | Delivered | E1 harness accepted; instrument current at `0272a5d9` (G-1). Haiku smoke: 2 of 2 tasks passed, one attempt each (`claude-haiku-4-5-20251001`). This is diagnostic, not a reliability estimate |
| Known-issue inventory | Incomplete | After the K2 dispositions on 2026-09-30, 45 actions and 32 FIXMEs are live. Of these, 4 actions and all 32 FIXMEs are original filings, so 52 of the 88 are retired; the other 41 actions were filed in S122. These counts predate the later K3 deletions (0708, 0815 and others) and ACT-1021 to ACT-1029. ACT-1023, ACT-1024 and ACT-1027 were deleted on 2026-09-30 after [adequacy](#backend-corrections--bounded-adequacy-2026-09-30), and ACT-0974, ACT-1021 and 0914 after [K4](#final-test-visit-k4--record-and-phase-5-adequacy-2026-09-30); their corrections are committed in `88bbbd12`. ACT-1026 and ACT-1028 (ordinary leaks) carry to S123 with approval ([approved delta](#act-1024-with-the-r3-retirement--approved-evidence-delta-2026-09-30)). ACT-1019, ACT-1020, ACT-1022, ACT-1025, ACT-1029, ACT-1030 and the new ACT-1032 carry under the [checkpoint carries](#phase-5-checkpoint-carries-approved-2026-09-30). Every other item has a disposition in the [approved final disposition](#final-disposition-proposal-2026-09-30) |

**Closed gates.** G-1 is satisfied: the eval instrument was current at
`0272a5d9` ([T1](#t1--eval-instrument-currency)). G-2 and G-4 are corrected
(ACT-0970 and ACT-0980 retired), as are G-3 and G-7 (ACT-0983 and ACT-0996
retired). Product acceptance of each is the user's. DT-1's carry is superseded
by TR-5.

### Remaining obligations

Classes:

- **D:** a demonstrated defect, observed by execution.
- **S:** a non-conformance confirmed in source, not yet executed.
- **L:** an unverified source lead.
- **E:** an evidence gap.

A bracketed gate names the item's former row. The persistence rows below are
current; the [final disposition](#final-disposition-proposal-2026-09-30)
replaces the former groups 2–5. [Approved carries](#approved-carries-and-exclusions)
lists every settled carry.

#### 1. REPL persistence and reload

Surface: Binary/int (`src/save.rs`, `src/process_form.rs`, watcher reload).

| ID | Item | Class | User-visible consequence | Evidence and mitigation | Recommendation |
|---|---|---|---|---|---|
| P1 | [ACT-0998](#act-0998--failed-reload-edit-loss-closed) face 1 [G-8]: a structural `deftype` edit on reload. §14.8 now requires the reload to fail, with a restart diagnostic and file retention. The `wrong-reject` class is void | Requirement change | Editing a `deftype`'s structure in a watched file needs a restart | Allocated as RB-1–RB-7 | Realized and adequate: [final adequacy](#restart-boundary--final-adequacy-2026-09-29) |
| P2 | ACT-0998 face 2 [G-8]: after a failed reload, the next definition turn can overwrite the external edit | Requirement change: the user's ruling of 2026-09-29 locks every failed module (§14.5 item 5, §15.2.3) | The user's edit to `user.cl` is lost after a type-error or parse-error reload | FL-1–FL-3 went RED, then GREEN | Realized and adequate: [final adequacy](#failed-reload-lock-and-removed-definitions--final-adequacy-2026-09-29) |
| P9 | [ACT-1007](#act-1007--removed-definition-stays-live-closed): a definition that a successful reload no longer defines stayed callable (§14.2 step 2) | Corrected by the whole-file rebuild: concrete functions, and generic functions (G1), including a generic caller removed with its callee (G2) | — | RM-1 to RM-5 went RED, then GREEN, and stay GREEN on the rebuild ([rebuild adequacy](#whole-file-rebuild-and-qualified-dependents--final-adequacy-2026-09-29)). The template widening was reverted: `cranelisp-types` equals HEAD and every baseline is +0/−0 | The user accepts |
| P10 | [ACT-1010](#act-1010--mod-target-module-closed): `/mod` plus a definition overwrites a module file this session never compiled; `/mod` creates a module for any name | Corrected: M1 (a startup-failed dependency) by the module lock; M2 and §3.9 target resolution by int §8.5.1 | — | M1, NAV-1, NAV-2 and pairs A and B went RED, then GREEN ([reload basket](#reload-basket--final-adequacy-2026-09-29)) | The user accepts |
| P11 | [ACT-1011](#act-1011--startup-failed-dependents-recompile-closed): a changed dependency did not recompile a dependent whose last attempt failed (§14.2 step 4, §14.6) | Corrected: the filed face, `c-new`, and the own-source faces at every stage | — | Every face's cell went RED, then GREEN, and the module rows are plant-proven ([final adequacy](#reload-tails-and-the-prelude-dependency--final-adequacy-2026-09-30)) | The user accepts |
| P12 | [ACT-1012](#act-1012--omitted-import-kept-closed): a successful reload kept an `import` its saved source omitted, and regeneration wrote it back (§14.2 steps 2–3, §15.1) | Corrected by the whole-file rebuild, with no public-API change | — | C2 went RED, then GREEN; C3 and RM-5 stay GREEN ([rebuild adequacy](#whole-file-rebuild-and-qualified-dependents--final-adequacy-2026-09-29)) | The user accepts |
| P13 | A dependent reached only by a qualified function call or type reference was not recompiled or locked when that module changed (§14.2 step 4, §14.5 item 5; the user's 2026-09-29 ruling) | Corrected by one reload edge predicate for selection and order | — | FQR-1 and FQR-2 went RED, then GREEN ([rebuild adequacy](#whole-file-rebuild-and-qualified-dependents--final-adequacy-2026-09-29)) | The user accepts |
| P14 | Review R1: a dependency's rebuild (watcher, `/mod`, T1 or T2) locks a startup-degraded entry, which closes §15.2.3's at-prompt repair | Ruled: §15.2.3 now requires the lock once a recompilation from the saved file fails. The as-built behaviour conforms | The user must save a compiling file to repair it. No source is lost | The R1 pair is GREEN ([reload basket](#reload-basket--final-adequacy-2026-09-29)) | The user accepts |
| P15 | [ACT-1013](#act-1013--every-publication-closing-a-qualified-cycle-is-refused-closed): a REPL publication that closed a qualified-reference module cycle was not reported as a circular-dependency error (§8.5.4 edge 6) | Corrected: the reload, fresh-load, increment and macro-clause faces | — | Every face's cell went RED, then GREEN, and the checkpoint rows are plant-proven ([final adequacy](#reload-tails-and-the-prelude-dependency--final-adequacy-2026-09-30)) | The user accepts |
| P16 | [ACT-1014](#act-1014--the-implicit-prelude-import-as-a-dependency-closed): the ruled prelude dependency (§8.8.1, 2026-09-30). A module the prelude reaches without a prelude reference is a cycle in every mode; its null-import opt-out is not | Corrected in every mode: the regression PD-2c, face C, the parity face T5 and the helper end | — | T5, PD-1 to PD-5 and PD-2c went RED, then GREEN; their controls and the repaired fixtures pass ([final adequacy](#reload-tails-and-the-prelude-dependency--final-adequacy-2026-09-30)). The helper-end row went RED, then GREEN, and is plant-proven ([helper-end adequacy](#act-1014-helper-end--final-adequacy-2026-09-30)) | The user accepts |
| P3 | SL-3 [G-8]: a rejected function redefinition was written by the next regeneration | Corrected; `partial-record-update` | — | `persist_typecheck_rejected_redefinition_not_written_by_later_regeneration` and `persist_commit_gate_rejected_redefinition_not_written_by_later_regeneration` went RED, then GREEN, and pass on the current source ([bounded adequacy](#persistence-p3-p4-and-p5--bounded-adequacy-2026-09-28)). Review F1 and F3 were repaired before the `63605970` checkpoint | The user accepts |
| P4 | SL-1 [G-8]: a `/mod` definition in a cache-restored dependency whose file has a top-level macro call was not saved | Corrected; `enumeration-miss`. The entry-module face was falsified, including through stdlib `def` | — | `persist_mod_turn_on_cache_restored_macro_expanded_module` went RED, then GREEN, with its fresh-session control GREEN; it passes on the current source ([bounded adequacy](#persistence-p3-p4-and-p5--bounded-adequacy-2026-09-28)). Faults M5, M7 and M10 were re-armed on the final unit text (review F3) before the `63605970` checkpoint | The user accepts |
| P5 | SL-2/F3 [G-8]: a declaration record stays stale after a successful reload | L | The next regeneration writes the old declaration over the edit | Fixed in S122 ([bounded adequacy](#persistence-p3-p4-and-p5--bounded-adequacy-2026-09-28)). §14.8 forbids the field-type reload that carried the fence, so the fence moves to a docstring-only reload (RB-2(b)) | No further correction |
| P6 | Redefining one member of a shared `begin` keeps the old sibling in the record [G-8] | L | A stale sibling is written back | A review note; never observed | Carried inside ACT-1005 (K8; approved 2026-09-30) |
| P7 | §15.4 rules 2 and 4 against [design §1.3](../../design/int/session-persistence.md#13-section-order) [G-8] | Spec–design conflict, read in both; T4 observed a trait written before a type entered earlier | Regeneration reorders the user's file. The header order is `mod`, `platform`, `import`, `export`, where rule 4 requires platforms, submodules, exports, imports. Each kind follows in alphabetical order, where rule 2 requires authorship order. Round trip holds | No cell observes rules 2–4, so rule 6 stays partial. Rule 4 names a `declare-platform` form the language lacks | **Carried** to S123/S124 with ACT-1005 (user, 2026-09-30; first deferral). Rules 2 and 4 stand; the as-built grouping is an accepted interim nonconformance. Falsifier: regenerate a file whose definitions were entered in interleaved kinds, and find them grouped |
| P8 | ACT-0994 [G-6]: a cached load completes against a later registration | L | Possibly a stale body after an edit during a cached load | Unobserved. RR-1's 2000-session evidence is separate | Carried (K8; approved 2026-09-30) |

### Final disposition proposal (2026-09-30)

**Approved by the user on 2026-09-30 as a whole**, including the disclosed
repeat carries: K1–K4 complete in Phase 5 and K5–K11 carry to S123. The
approval authorizes no commit or phase transition and infers no new semantic
rule. The named owners, limits, revisit triggers and evidence below are the
carry contract. Classes: **D** observed defect; **S**
nonconformance confirmed in source, not executed; **L** unverified lead;
**E** evidence or maintenance debt. A deferral count is stated where a record
exists; "unknown" means no count was recorded, and the filing sprint shows how
long the item has been open.

Evidence currency, checked 2026-09-30 against later deliveries:

- **Cancellation (R1) is current.** `reactor.rs::block_on_reactor_capped`,
  behind `block_on_reactor`, still builds one `Supervisor` per drive, and a strand still has no link to its
  launch context. No reactor behaviour changed after ACT-0977 was filed.
- **Ownership measurements are stale, not disproved.** 0907's 68 B per call
  was measured in S118, before the runtime-owned IO release and the `Pure`
  payload witness were delivered; its current value is unknown. 0934 has no
  executing witness for a heap payload in an unrun `Bind`. The source bases of
  ACT-0974 (`fn_as_value.rs`, unchanged since filing) and ACT-0976 (the
  runtime-error path in `expander.rs`, where later changes are tests and
  dependency recording only) are as filed and unmeasured.
- **0907's refusal face is closed.** Its seven S118 refusal cells pass in the
  last full run; that passing state is accepted as closure evidence for the
  refusal. The balance cell and the refusal-era text remain.
- **0694's captures predate the fixes that bear on them.** Class I (one glibc
  corruption capture, S115) predates the Q4 macro-ownership correction; Class
  II (publication ordering, S121) predates the S122 publication and
  lost-wakeup corrections. Current green runs neither reproduce nor retire
  them. The one-off `resource_serial_diff_token_parallelizes` reactor panic
  (2026-09-24) is listed in 0694 as an unclassified member.

#### Fix now (Phase 5)

| Package | Items | Class | Impact | Minimum remaining work | Gate |
|---|---|---|---|---|---|
| K1 Batch missing entry | C1 ACT-1004: `--run` and `--link` on a missing entry file report `entry module has no 'main' function` (`src/exe.rs::validate_main`), where CLI §0.5.5 rule 2 requires the missing file named | S | The commonest invocation mistake gets a misleading error | `test`: one RED per mode, with the passing `--test` leg as control. `dev`(src): one missing-source check shared by batch callers, with its unit, keeping the REPL's empty-module start. `review`(src), then bounded QA adequacy | None; the requirement is approved and no API changes |
| K2 Ownership measurement | R2: 0907 balance cell (`Functor IO` instance); 0934 (heap payload in an unrun `Bind`); ACT-0974 (`str-len` and siblings as function values; candidate double discharge); ACT-0976 (residue after a macro runtime error). R3: 0694 Class I | L/E | Leak, double discharge or heap corruption in ordinary programs | One `test` visit, evidence only: a marginal pair per R2 item on the detection-proven harness, and one bounded Class I characterisation under load with an armed allocator mode, recording run count and load. A balanced pair retires its item. A confirmed imbalance becomes a committed RED and is carried (K7) unless it is a double discharge, use-after-free or corruption; QA then returns it as a fix-now item with its attribution | None for the evidence. A new fix-now item needs the user's approval |
| K3 Truthful records | Owner retirements: 0745, 0868, 0889 (narrow it; keep the 46 as the record), 0789, 0906, 0708 and ACT-0965 item 1 (`dev`/`design`/`arch`); 0914, 0815, 0841 (QA, after their mirrors); ACT-1002 (fix committed in `63605970`); ACT-0958, after `design`(backend) drops it from 0915's `refers_to`. `test`: the present-tense framing in `tests/spec_08_modules.rs`, the exemplar `<= 1_400` cell, and `fixed=S122/<sha>` on the 18 unstamped markers (the sha of `63605970` or `e4062202` where the fix is committed there; the next commit otherwise). ACT-0986 item 2: `spec` makes the §16.5 example runnable; frontend `dev` corrects one test citation. QA adds the reactor-panic member to 0694. `design`(int) reconciles the pending-review wording in its status record. The 0907 refusal face retires with the stale text routed under Later phases | E | Stale records misroute later work and overstate open defects | Mechanical edits by each owner, verified against source as the first act; no behaviour change, no new evidence | None |
| K4 Phase-5 exit evidence | The committed final tree after K1–K3 | Acceptance evidence | — | Fresh `cargo nextest run --no-fail-fast`, the agent lane through its launcher, the public-API guard, citation checks and the document checker, with provenance. Every RED must trace to an open filing | The user's Phase 5 → 6a approval |

#### Carry to S123 (approved; owner QA for intake unless named)

| Package | Items | Class | Why carry | Minimum work when resumed | Gates | Deferral |
|---|---|---|---|---|---|---|
| K5 Names read by their written spelling | N1 ACT-0997 (closed): renamed import and export entries are rejected at parse, including the §8.3.5 self-rename (`module_extract.rs` still calls `expect_symbol`). N2 ACT-1001 P-3: `impl_check.rs::resolve_impl_trait_ref` still maps `Ambiguous` to `unknown trait`, dropping the §8.6.5 alternatives. N3: P-2, [ACT-0985](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0985-typecheck-forward-reference-and-hkt-intake.md), ACT-0987, ACT-1003 (closed S125) and `typecheck.md` §11 residuals | N1 D; N2 D (diagnostic only; the rejection is correct); N3 L | One mechanism (a reader resolves the written spelling) recurring four times in S122; N1 needs a public `ImportNames` change. No memory-safety face; renaming has a workaround | `test`: N1 and N2 REDs and one N3 probe basket. `design`(typecheck): converge readers on the canonical key. `arch`: the `ImportNames` packet, carrying the persistence impl-identity obligation | N1: inter-crate API user gate | First (filed S122); `typecheck.md` §11 residuals unknown |
| K6 Platform admission | C2 ACT-0973 (closed S124; the requirement is in [the IO specification](../../spec/10-io.md)): a `platform` form in a non-entry module is skipped (`process_form/platform.rs` says "silently ignored per §10.9.1"; §10.9.1 requires a compile-time error). C3 ACT-0979 (closed S125) and FIXME 0933 (closed S125): `require_io_return` checks only the `IO` return. C4 Q12: `got_data_symbol_name` collision between a module `platform-x` and a platform `hx` | S (C4 static only) | Reached only by platform or library authors; C3 needs a spec answer; C4 needs contrived names | `test`: REDs with entry and root-level controls. `dev`(src): one gate at the mint. `arch`: C4 falsifier fixture | C3: `spec` question (does "contain" extend through a named ADT's fields?). C4: user naming decision if a loader rule is chosen | ACT-0973, ACT-0979: first. 0933 (S119), Q12: unknown |
| K7 Runtime concurrency | R1 ACT-0977: launched work is not cancelled with its launching context (§10.12.7 item 5; item 6 drain unevidenced). R4: ACT-0975 (closed S124 on fence F-0975), ACT-0981 (closed at S124; Git history). Any K2 non-memory-unsafe RED | R1 S; R4 L | R1 is an approved requirement whose realization needs `arch` and `design`(intrinsics) and a new completion witness; R4 faces are a rejected program or invisible lost parallelism | `test`: R1 RED on synthetic leaves with a winning-branch control and a completion witness, then `arch` → `design`(intrinsics) → `dev`. R4: probes against their falsifiers | R1: any public or schema change follows the API gate | First (filed S122) |
| K8 Persistence leads | P6 (redefining one member of a shared `begin` keeps the old sibling), folded into ACT-1005's literal-cluster cases. P8 ACT-0994 | L | Never observed; P6 shares ACT-1005's regeneration writer | Falsifiers: redefine one member and regenerate; edit during a cached load | None | First |
| K9 Diagnostics and discovery | C5 [0915](../../design/arch/fixmes/0915-codegen-diagnostic-exposes-mangled-doubled-internal-subjects.md): doubled prefix, `0..0` span, mangled subject in codegen diagnostics. C6 ACT-0986 (closed) item 1: in-language `discover-tests` excludes a mistyped test without the warning REPL §16.1 requires (`discover_eligible_tests` discards it); the host runner warns | S | C5 has no public trigger after G-7 and ACT-0999. C6 needs an extern warning channel (`arch`/`design`) | C5: `design`(backend, int) with the falsifier "any public codegen error". C6: a RED, then the warning channel. The requirement stands; the user may instead narrow it through `spec` | C6 narrowing would be a requirement change | 0915 (S118): unknown. ACT-0986: first |
| K10 Run-dependent residual | 0694 Class II, Class III, the inverse-polarity member and the reactor panic | E | Attribution needs load-shaped experiments; no member has reproduced on the current source | Class II D2/D3 experiment at the publication boundary; captured isolation-versus-load runs for the rest | None | Unknown; open since S114. If `sprint`'s history shows two prior deferrals, METHOD §2.4.5 sign-off applies |
| K11 Assurance maintenance | Evidence tails 0761, 0785, 0811, 0848, 0857, 0863, 0891, 0900, 0903, 0929, 0931, 0747, into [ACT-0962](../../sprints/actions/ACT-0962-coverage-assurance-and-shared-standard.md)'s deferred coverage increment. One public-API baseline batch through `arch`: ACT-0955 (approved format), ACT-0963 item 2, ACT-0971. QA's L-B1 corpus decision. Formatting drift and clippy warnings in the types and platform crates | E | No compiler acceptance authority; the baseline batch needs one user confirmation of a non-empty generated diff | Per filing | Baseline batch: non-empty-diff user confirmation | 0747, 0761, 0891: at least the second (each records an earlier deferral); ACT-0955: first (in S122 scope); others unknown. METHOD §2.4.5 sign-off applies where a count reaches three |

#### Later phases (S122 work, not carries)

- **Phase 6a/6b:** the backend audit; 0800 Face 3 (stdlib); 0907's
  refusal-era text (`training` examples 21 and 23, `docs` limitation notes,
  `test` demo segment, stdlib `core.io` self-tests); 0907 item 3, whether
  `/info Bind` must introspect (`spec` on `repl/`).
- **Phase 7:** the principle and register review (0776, 0783, 0938, 0939,
  0942, 0943); ACT-0969; audit-action owners ACT-0964–0968, 0978 and 0982 at
  the audit disposition; shared-package contribution.

### Approved carries and exclusions

- **Exclusions approved at Phase 1 on 2026-09-09:** LLVM, 0050, 0463,
  ACT-0951, ACT-0952 and ACT-0953.
- **User deferrals:** ACT-0959, 0960, 0961, 0962, 0972, 0988, 0991, 0992,
  0993 and 0995; cache-corruption hardening C-A; ACT-1009, restore to last
  known good (2026-09-29); ACT-1005, the macro-order and literal-`begin`
  round-trip edge cases, to S123 or S124 (2026-09-28, first deferral); P7, the
  authored and structural section order of regeneration (REPL §15.4 rules 2
  and 4), with ACT-1005 (2026-09-30, first deferral); ACT-1015, ACT-1016 and
  ACT-1017 to S123 (2026-09-30, first deferral each; ACT-1015 remains an
  unconfirmed lead).
- **D1 (2026-09-10):** failed-turn recovery is evidenced through the private
  witness `src/worker/tests.rs::ordinary_replacement_compile_failure_restores_prior_instance_and_session_state`.
  It satisfied ACT-0958, which is now retired.
- **Lint deviation:** the 23 `result_large_err` instances
  ([runner adequacy](#shared-test-runner--final-adequacy-2026-09-28)).
- **DT-1 carry:** superseded 2026-09-28; TR-5 of the [shared test runner delta](#shared-test-runner-and---test--evidence-delta-2026-09-28) replaces it.
- **Final disposition (2026-09-30):** K5–K11 carry to S123 as written, and
  each QA-owned filing records its package. The approval is scoped:
  - ACT-0986 item 1 carries (K9); item 2 is S122 work (K3).
  - ACT-0963 item 2 carries in the K11 baseline batch. Item 1, the stale
    catalog count in the intrinsics crate rustdoc, is in no package; `sprint`
    decides its disposition.
  - ACT-1001's P-2 and P-3 carry (K5); P-1 is closed.
  - K2 carries nothing yet. An ordinary confirmed leak becomes a committed
    RED carried under K7. A double discharge, use-after-free or corruption
    returns to the user with its attribution for a fix decision.
  - Repeat carries in K11 (0747, 0761 and 0891, each at least a second
    deferral) are approved. Where the table says "unknown", no count exists
    and none is inferred.
- **Phase-5 checkpoint (2026-09-30):** the residuals below carry to S123.

No other item has an approved carry.

#### Phase-5 checkpoint carries (approved 2026-09-30)

The user approved these carries with the Phase-5 checkpoint, as proposed in
`sprints/archive/sprint-122.md` "Phase-5 checkpoint proposal". QA verified each filing's
central claim against its `refers_to` source on 2026-09-30, at `88bbbd12`,
before recording it. Each filing keeps its observation, falsifier and
completion evidence; its first S123 act is stated below. Deferral counts
follow the rule above: "unknown" means no count was recorded.

| Item | Class | Package | Filing | First S123 act | Deferral |
|---|---|---|---|---|---|
| Cancellation face: a losing `select` or `race` branch holding a `Pure` with a heap payload | E | K7 | FIXME 0934 (closed S124 on fence F-0934) | `test`: one armed executing balance observation of the losing heap-payload branch. `concurrency_fanout::fresh_select_in_continuation_rc_balanced` covers a scalar payload only | This face: first. The filing, open since S119: unknown |
| 0694 Class I, beside the K10 members | E | K10 | 0694 | Bounded attribution: the scrub mode, a single-threaded run at identical load, and the `--link` and REPL faces; otherwise an explicit user residual disposition | Unknown; open since S114 |
| Worker requeue refused once | L | K10 | ACT-1025 (resolved S123) | `dev`(src): the source read and the self-attributing pool assertion; QA classifies | First |
| Exemplar warm solve retains 51 | D, ordinary leak | K7 | ACT-1018 | The ordinary-leak rule's use is confirmed. The RED stays committed and un-ignored; `test` reduces it to a stranded type and site | First |
| Match-arm branch push reads +2 | L, ordinary leak | K7 | ACT-1022 | `test` commits the `MarginalPair` the filing names; QA attributes | First |
| Unreadable entry file | L | — | [ACT-1019](#act-1019--unreadable-entry-file-closed) | `spec` locates or asks for the requirement; `test` then reduces | First |
| Dotted CLI entry target file mapping | L (requirements disagree) | — | ACT-1020, closed S123 | `spec` returns the user's answer; `test` then reduces | First |
| Tail-argument ownership and alias shadowing, with leads L2–L7, L9 and L10 (`design/backend/ownership-codegen.md` §13.3) | ACT-1030 D, memory-unsafe (use-after-free); ACT-1029 and the leads L | — | ACT-1031 (closed), over ACT-1029 (closed) and ACT-1030 (closed) | The [L6 and R1 cells](#act-1029-r1-probe--t0-control-fault-and-redesigned-delta-2026-09-30), halves observed separately; then the remaining leads against their falsifiers | First |
| Test-cache directory isolation | E, maintenance | — | [ACT-1032](../../sprints/actions/ACT-1032-test-cache-directory-isolation.md) | `test` identifies every in-place writer and moves each to a fresh directory or `--no-cache` | First |

- **ACT-1030 stays open and observed.** Its guard,
  `vec_push_match_binder_same_name_shadow`, stays failing and un-ignored. The
  carry defers the investigation; it does not accept the fault.
- **Expected REDs at the checkpoint.** ACT-0976, ACT-1018, ACT-1026 D1-M and
  D1-L, and the ACT-1030 guard. The checkpoint suite ran 6,515: 6,510 pass,
  5 fail and 1 is skipped (`.local/s122-checkpoint-suite/nextest.log`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Not a carry.** The intrinsic ownership wording correction (safety
  register R22) is `arch`'s S122 work.

#### Phase-6a intake: two intrinsics leads (2026-09-30)

`arch` reported both leads during its R22 visit. QA checked each against
source at `88bbbd12` and ran no probe.

- **`runtime/rc_underflow_check` — latent hazard, filed as
  ACT-1033 (resolved by S124 row D11)
  to `arch`.**
  - Confirmed: the catalog declares one parameter, but the function takes
    two. No backend site emits a call to it.
  - Nothing can observe it, so there is no reproduction and no defect. The
    public function must be retired or corrected, which needs the
    public-API user gate.
- **`ivar_dealloc` does not release the thunk — no defect and no filing.**
  - Confirmed: `dealloc_ivar` frees the error String and the cell. Only the
    force that claims the cell releases the thunk (`ivar.rs`).
  - An unforced cell is never freed. Both emitters, `apply.rs` and
    `let_if.rs`, call `cranelisp_ivar_spark` right after
    `cranelisp_ivar_create`. The spark task holds its own reference and
    releases it only after its own `ivar_force`. So a claiming force always
    runs before the reference count can reach zero.
  - Grade: asserted, with a named falsifier. The falsifier is an emitted
    `cranelisp_ivar_create` that some path releases without sparking or
    forcing, such as a later spark-cancellation change. The imbalance would
    show under `CRANELISP_ALLOC_PARITY`.
  - Routed synchronously to `arch`: state this precondition on the
    `cranelisp_ivar_create` row of the
    [named-intrinsic conventions table](../../design/arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics).
    The row currently leaves the unclaimed case unstated.

#### Phase-6a intake: training and docs leads (2026-09-30)

QA probed each lead with `target/debug/cranelisp`, built after `88bbbd12` <!-- doc-check: literal reason="Build output path named on purpose" -->
with no source edits since. Every probe ran in a fresh scratch directory under
`.local/qa-s122-6a/`; no Cargo build was made. A release binary built on <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
2026-09-29 at 09:31, before `e4062202`, served as the regression control.

- **F1 (training): confirmed defect, filed as
  ACT-1034 (closed S124).**
  - A parametric impl's method instance cannot call a polymorphic callee whose
    instance depends on the impl's type variable.
  - The refusal is `undefined function: <template>` at codegen. It violates
    §7.3.3 and §5.4.3, whose canonical example has this shape.
  - The constraint and self-recursion are not the cause; the controls in the
    filing establish that.
  - A3 and C3 add REPL/batch divergences in opposite directions.
  - The fault predates `e4062202`. The attribution is provisional
    (`carrier-loss` hypothesis, producer unobserved).
- **F1 by-product: confirmed defect, filed as
  ACT-1035, closed S123.**
  - In the REPL, a parametric impl defined after a concrete impl of the same
    trait makes calls to the concrete method crash the session with SIGSEGV,
    in 10 of 10 sessions. `--run` is correct.
  - This violates REPL §5.1. The fault predates `e4062202`.
  - Training's reported control, "`(size (Yep 41))` exits 42", holds only in
    batch mode.
- **F1 stale records, repaired.**
  - QA replaced the TB-24 "wrong-reject on HEAD" annotations on
    `spec/07-traits.md` §7.3.3, §7.3.5 (heading and the Case-1 `(Option a)`
    row) and `spec/05-definitions.md` §5.4.3. TB-24 was fixed in `3297adf8`
    (S113), and all three target forms accept and dispatch at HEAD.
  - Both polymorphic-implementation bands now read partial and cite ACT-1034
    and ACT-1035.
  - Routed to `test`, in its own files:
    - the stale NOTE at `tests/spec_07_traits.rs` above
      `conventional_impl_exactly_arity_target_accepts_arity_gate_fence`;
    - the "RED at HEAD" framing and the missing `fixed=` field on the TB-24
      and MC-TB24b cells;
    - the "RED today" framing of `spec_10_io.rs::batch_main_pure_int_return_is_rejected`.
- **F2 (training), entry-module prefix: widens
  ACT-1017 (resolved S123; filing in Git history).**
  - The entry-module wrapper repeats the span under `module error` and
    `type error`.
  - Whether §5.5 governs module-load wrappers is still `spec`'s reading, so
    this is not yet classified as a defect.
  - The same probe showed `--run` rendering a dependency's span as a line and
    column of the entry file, and `--link` rendering `0..0` under three
    prefixes. Both are recorded in ACT-1017. Its user-approved carry is
    unchanged.
- **F2 (training), `main` refusal location: confirmed defect, filed as
  ACT-1036 (since carried by its failing test).**
  - `src/exe.rs::classify_main_return_type` raises its codegen-category
    refusal at `Span::SYNTHETIC`.
  - Batch output is `p.cl:1:1: error: codegen error at 0..0: main must return …`,
    even when `main` is on line 2. This violates the first §5.5 bullet and
    REPL §5.1.
  - The existing cell `spec_10_io::batch_main_pure_int_return_is_rejected`
    checks the refusal and its wording, not its location. That is the
    coverage gap.
  - Allocation: `test` extends that cell, RED, with `main` on line 2,
    asserting a location at line 2 and no `0..0`, in both batch modes.
    `design`(int) chooses the span, and `dev`(src) adds the unit row.
  - Filed separately rather than folded into 0915: the raise site is in
    `src/exe.rs`, outside 0915's named obligations, and has its own fix.
- **FIXME 0915's K9 carry: falsifier fired.**
  - K9 carried C5 because no public codegen error remained. Its falsifier is
    "any public codegen error".
  - ACT-1034's refusal and the `main` refusal are two public codegen errors
    today:
    - ACT-1034's has a doubled prefix, a module-doubled subject and a `$`
      mangle;
    - the `main` refusal has a `0..0` span.
  - QA recommends that `sprint` return the K9 carry of 0915 to the user with
    both witnesses. That filing belongs to `design`, so QA does not edit it.
- **D1 (docs): confirmed.** The docs leg of 0907 obligation 2 is satisfied
  (no refusal-era text at `dc78ddbe`, at `88bbbd12` or in the working tree).
  QA recorded this on 0907.

#### Phase-6a intake: audit and review leads (2026-09-30)

QA probed with `target/debug/cranelisp`, built after `88bbbd12`, in fresh <!-- doc-check: literal reason="Build output path named on purpose" -->
directories under `.local/qa-s122-6a/vs/`. The 2026-09-29 release binary was <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
the regression control; all three defects below are present in it.

- **Audit F2, `vec-set` bounds: confirmed memory-unsafe defect, filed as
  ACT-1037 (closed; see [its record](#act-1037--vec-set-bounds-check-closed)).**
  - On a uniquely held Vec, an index of −1, the length, or beyond corrupts the
    heap (glibc abort or SIGSEGV). A shared Vec silently ignores the write.
    `vec-get` panics at the same indices.
  - The CLIF of a `vec-set` function has no index comparison; the `vec-get`
    sibling has one.
  - Coverage gap: no cell asserts either Vec bounds panic. The §12.7.2.1 band
    now says so.
  - It returns to the user under the K2 rule. QA recommends an S122 fix.
- **Review finding 2, trace wrappers: confirmed defect, filed as
  ACT-1038 (closed at S124; Git history).**
  - `(trace (fib 12))` records 2 of 465 `fib` frames. It leaks exactly two
    blocks per missing frame (926), because `fib`'s own body sparks and the
    trace-body spark exclusion is only lexical.
  - `CRANELISP_NO_LENIENT=1` records all 465 frames and balances.
  - This violates §4.12.2 items 2 and 3.
- **Found while attributing ACT-1038: filed as
  ACT-1039 (closed at S124; Git history).**
  - Under `--run`, a trace records no user-function frames. The REPL records
    5 for `(trace (fib 3))`, and the committed `--link` cell records `work`.
  - The attribution is provisional.
- **Review "outside this diff", catalog signatures: latent, no defect.**
  Recorded by widening
  ACT-1033 (resolved by S124 row D11).
  - No backend site emits `runtime/string_read`.
  - All four `runtime/panic` sites discard the declared result.
  - The common cause is hand-copied signatures. A derived signature is the
    preferred control.
- **Bands (annotation brackets only).**
  - `spec/12-runtime.md`: the §12.7.2.1 heading and its Vec bounds row.
  - `spec/04-expressions.md`: §4.12, §4.12.2, §4.12.3 and §4.12.9.
- **Vocabulary.** `missing-runtime-check` is added to the `class=` list in
  `tests/AGENTS.md`, for ACT-1037.

#### Phase-6b intake: the panic sentinel and test's RED questions (2026-09-30)

QA probed with a copy of `target/debug/cranelisp` built after `88bbbd12`, while <!-- doc-check: literal reason="Build output path named on purpose" -->
`dev`(backend) worked on ACT-1037. Each session ran in a fresh directory under
`.local/qa-s122-6b/sentinel/`. The 2026-09-29 release binary was the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
regression control. QA ran no Cargo command.

- **`design`(backend) lead, panic sentinel: confirmed memory-unsafe defect,
  filed as
  ACT-1040 (closed).**
  - A panic in a callee returns `0`, and a caller that uses the result as a
    heap value dereferences it. The process dies with SIGSEGV in the REPL,
    `--run` and `--link`, and inside `catch-runtime-error`.
  - The fault reproduces through a division-by-zero site and on a pure
    release of the sentinel.
  - Confirmed at the CLIF seam, with controls that each change the panic
    frame, the consumer type or the index. It predates S122.
  - It returns to the user as a fix decision. QA recommends committing the RED
    now and having `design`(backend) cost the propagation mechanism first.
  - New class `unpropagated-panic`.
- **Found in ACT-1040's control, filed as
  ACT-1041 (closed).**
  - `--run` reports an uncaught panic as `codegen error at 0..0` with a
    doubled `runtime panic:` prefix. It is a second reader of the panic slot.
  - §12.7.5 and REPL §10.3 R8 disagree on the prefix; that question goes to
    `spec`.
  - A third witness for 0915's K9 falsifier.
- **Found in C1: widens
  [ACT-0985](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-0985-typecheck-forward-reference-and-hkt-intake.md).**
  - In one batch cluster, an impl body is refused when the impl it needs is
    declared later. That is a §5.13.1 `wrong-reject`.
  - The RED is allocated now; the approved carry defers only the correction.
- **Test's open questions.**
  - *ACT-1037 R4 locus:* `vec_set_copy` is accepted. The shared arm's silent
    drop lived there, and a locus records where the bug lived.
  - *ACT-1034 C1, batch-only:* accepted. With the parametric impl first,
    every mode refuses the body (ACT-0985). With `impl Size Int` first, the
    REPL crashes (ACT-1035). The filing's earlier REPL value of 42 did not
    reproduce and is repaired. C2 carries the REPL control, and C1 gains a
    REPL leg with ACT-1035's correction.
  - *Class labels:* ACT-1038's `shared-state-write-race` is confirmed, and
    the "provisional" suffix goes. The other labels stay provisional, each
    with a named re-class point:
    - ACT-1034's `carrier-loss` stays until the producer is observed.
    - ACT-1035's `mode-divergence` is a face; the candidate mechanism class
      is `null-got-slot`.
    - ACT-1036's `check-gate-leak` stands if `design`(int) moves the refusal
      check-side. If the refusal only gains a span, QA re-classes it.
    - ACT-1039's `mode-divergence` becomes `enumeration-miss` if the wrapper
      set is shown to omit the user module's slots.
  - *ACT-1038 frame-count premise:* yes. A cheap premise leg on an untraced
    child (`CRANELISP_SPARK_STATS` spawns > 0) stops a change to spark
    admission from silently emptying the guard. Its detection is shown in
    both directions (14 spawns lenient; no stats line with
    `CRANELISP_NO_LENIENT`). Recorded on ACT-1038.
- **Bands (annotation brackets only).**
  - `spec/12-runtime.md`: §12.7, §12.7.2, §12.7.2.1 and its Vec bounds row,
    §12.7.5, and §12.7.8 with items 1–5.
  - `spec/07-traits.md` §7.3.3 and `spec/05-definitions.md` §5.4.3.
  - `spec/04-expressions.md`: §4.12.2, §4.12.3 and §4.12.9.
  - `repl/spec/05-error-presentation.md`: §5, §5.1 and §5.5.
  - Three headings had claimed `[Tested]` over untested children: the
    runtime Error Model and Runtime Panics headings, and the REPL Error
    Presentation heading. Each now carries its lowest child's level.
- **0907 obligation 2, training leg: satisfied.** Examples 21 and 23 carry no
  refusal-era text in the working tree. Recorded on 0907.

#### K3 — QA-owned records (2026-09-30)

Each item was verified against its source before disposition.

- **Retired: ACT-1002.** The fix is in `63605970`, typecheck has no later
  change, the A1 and A3 records are in `typecheck.md` §11, and the bands and
  `fixed=S122` markers are applied. `test` appends the sha under K3.
- **Retired: 0841** (deleted 2026-09-30). `spec/09-macros.md` §9.10.12
  specifies `when`/`unless`, the three cells cite it, and no inbound link
  remains.
- **Retired after the demo replay: 0914** (deleted 2026-09-30, after K4
  step 5). Both mirrors are corrected: the interim clause in
  `repl/spec/03-slash-commands.md` §3.7 is gone, and `test` rewrote the demo's
  closing note. QA restored that requirement's band to the Q6 cell.
- **Retired: 0815** (deleted 2026-09-30). `dev`(stdlib) removed the ceiling
  commentary (`.local/s122-k3-stdlib-dev-result.md`), including the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `plan-stdlib.md` §3.3 and §6.3 mirrors. `sprint` delinked the inventory, and
  no link to the filing remains.
- **Retired: ACT-0958** (deleted 2026-09-30).
  - 0915 no longer names it.
  - The D1 private witness is in source, and the four public cells now run as
    success controls.
  - The S117 record, kept only for ACT-0958, retired with it.
- **Resolved, awaiting its owner: 0708.** PLAN now points its int tail at
  `design/int/int.md` §16.0 instead of the filing.
- **0694:** the reactor panic is listed as an unclassified member, and the
  existing classes are unchanged.
- **Unallocated observation:** the band on `spec/09-macros.md` §9.10.12 still
  reads `[S121]`, and `unless` has no executing cell.

**Remaining K3 items that touch QA records (checked against source
2026-09-30).** Each waits on its named owner, and QA acts on its completion.

| Item | Waiting on | QA's act |
|---|---|---|
| 0914 | Done: K4 step 5 replayed the demo clean, with the closing note at `live +0` | Deleted 2026-09-30 |
| 0708 | Deleted by its owner, `design`(int), in the working tree | None |
| 0868 | `dev`(stdlib) repoints `stdlib/AGENTS.md:81`; `sprint` repoints the inventory; then `dev`(src) deletes it | None. `tests/cache.rs::cache_restored_parent_enrols_private_test_child` is adequate acceptance evidence. The missing owner unit pin is a METHOD §2.2 debt of `dev`(src), which adds it at its next touch of `cache_restore.rs`. It is not a K4 condition |
| 0889 | `test`: the "ambient 1143" test comments that `dev`'s K3 report lists | None. The narrowed filing stays open with its 46 |
| 0604 sweep | `test`: the retarget in [K1 adequacy](#k1--bounded-adequacy-2026-09-30) | None |

#### K2 — results and QA dispositions (2026-09-30)

`test` ran the pairs on source `f0d1006f…` with `CRANELISP_RC_DEC_CHECK`
armed. The harness capability fence passed 3/3. QA attributed ACT-0974 with
diagnostic probes on the same-source debug binary
(`.local/s122-k2-attribution-qa/`), which are not committed evidence. Each <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
dated record is in its filing.

| Item | Result | Disposition |
|---|---|---|
| ACT-0974 ([retained record](#retained-records-of-the-deleted-filings)) | **Double discharge, with a use-after-free face.** A closure wrapper for any of the six only-read String externs releases an argument the consuming shim already consumed. Direct-call and user-function-value controls pass. The one curried shape probed balances | **Returned to the user for a fix decision; not carried.** The user approved the fix on 2026-09-30 ([class delta](#act-0974-extern-entry-convention--prepared-evidence-delta-2026-09-30)). The proposed owner is `dev`(backend), realizing the already-designed repair in `non-concrete-release-contract.md` §7.6. No API change is expected. The REDs are `string_primitive_value_discharge`'s minimal and family cells |
| 0907 balance cell | Balanced: marginal +3/+3, residual 0 | Balance obligation retired. The filing stays open for its Phase 6a/6b text and introspection items |
| FIXME 0934 (closed S124 on fence F-0934) | Unrun `Bind` balanced: marginal +6/+6, residual 0 | Unrun-`Bind` face retired. The filing narrows to the losing-branch cancellation face, which no package names. `sprint` asks the user: carry it (K7) or do it in S122 |
| ACT-0976 (closed) | Ordinary leak: residual +2 (the argument tree), with no seam violation | RED retained and carried under K7, first deferral. It asserts §12.3.1, not a Rule 3 protocol regression |
| 0694 Class I | Not reproduced in 600 loaded runs (620 in total) across unarmed, RC-dec-check and quarantine arms | Unattributed; absence neither attributes nor retires it. `sprint` asks the user to add it to the K10 carry |
| ACT-1018 (from K3) | The exemplar's exact-balance cell reads 51 retained against a warm premise of 0, deterministic across two runs | New intake. RED retained and carried under K7 by the ordinary-leak rule, first deferral. `sprint` confirms this use of the rule with the user |

**Coverage attribution (ACT-0974).** Value-position ownership evidence used
user bodies only. No cell paired a primitive function value with a consuming
extern shim, which is the only case where the declared mode and the physical
convention differ. The new family cell is the discriminating condition.

**K4 expectations.** The [final test visit](#final-test-visit-k4--settled-delta-2026-09-30)
holds the current expected-RED set. It supersedes the earlier records here.

#### K1 — bounded adequacy (2026-09-30)

**Adequate.** `review`(src) (`.local/s122-k1-review-result.md`, source <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`fefd41e8…`) found no blocking or required item and reproduced 7/7 module and
7/7 e2e cells. ACT-1004 is deleted at commit.

Review dispositions:

- **A1** (advisory, `dev`(src)): shorten the `expander.rs` shield comment at
  its next touch.
- **A2** (QA): held by construction, as below. No cell is allocated.
  `design`(int) should either restate §6.1.1's two absence observations as
  structural or drop them.
- **A3** (QA): the dotted-target file mapping is a requirement conflict that
  predates K1:
  ACT-1020, closed S123.
- **O1:** the 0604 handoff below.

- **Basis.** `e4062202` plus `fefd41e8…`, re-hashed. QA ran no Cargo; the
  executed evidence is the `dev` and `test` logs cited in
  ACT-1004.
- **Discrimination.**
  - The `--run` and `--link` cells went RED before the fix for the intended
    reason (`no 'main'`), then GREEN.
  - The shared predicate rejects the misdiagnosis shape (self-test).
  - The `--test` and REPL controls hold.
  - The unit rows discriminate refusal before registration, the "is `Run`"
    mistake (the Link twin), absence versus emptiness, and a project-root
    probe standing in for the resolver (the lib-directory row).
- **Held by construction.** int §6.1.1's absence clauses (no `no 'main'`
  text; no executable under `--link`) are discharged by the refusal preceding
  registration and by `main.rs`'s `startup?` preceding `link_by_name`. They
  are not separately asserted.
- **Traceability.** CLI §0.5.5 `--run` and `--link` are banded `[Tested …]`.
  `+Neg` is not claimed.
- **Consequence handoffs.**
  - `test`: `tests/index_race_foreground_0604.rs` runs `--run di.cl` with
    only `user.cl` written, so its recipe never compiled before K1. After K1
    it stops at the missing-entry refusal, and its absence-only assertions
    still pass vacuously.
    - Retarget it to `user.cl`.
    - Require the positive reach signal its own comment names
      (`no 'main' function` on stderr), so absence can no longer satisfy it.
    - Run that one binary. A signature hit after retargeting is intake, not
      a fix.
  - `design`(int): the int §6.1.1 status and its line naming the renamed
    session test (the `dev` report).
- **Residual.** An unreadable entry registers as empty:
  [ACT-1019](#act-1019--unreadable-entry-file-closed),
  class L, with no requirement located. It and ACT-1020 go into the Phase 5 →
  6a presentation, not a separate question cycle.

#### Backend corrections — bounded adequacy (2026-09-30)

**Basis.** HEAD `e4062202` plus the uncommitted backend diff `54457188…` and
its untracked test modules, binary `6c5001c2…`. The executed evidence is:
- `test`'s V2 (`.local/s122-backend-v2-test-result.md`, logs under <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-backend-v2-test/`): 178 of 180 pass, and the only REDs are the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  carried D1-M and D1-L;
- `dev`'s RED-first log (`.local/s122-1024-dev/red-first.log`); <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- the primitives review and ACT-0974 adequacy recorded
  [below](#act-0974-extern-entry-convention--prepared-evidence-delta-2026-09-30).

Other inputs:
- the combined `review`(backend) (`.local/s122-backend-combined-review-result.md`), <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  with no blocking finding;
- `design`(backend)'s reconciliation (`.local/s122-backend-final-design-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

QA read source and ran nothing. Since V2, the backend has received only `dev`'s
comment and guidance repairs, which claim no runtime change; K4 re-measures it.

| Action | Judgment | Deciding evidence |
|---|---|---|
| ACT-1024 | **Adequate; filing deleted** | W1, W-P, W-L and W-LOOP are GREEN armed at V2, with W-LOOP's reuse difference equal to its steps. The producer and escape-axis units went RED, then GREEN. The goldens equal checkpoint A (`1e461dac…`), and the public API is +0/−0 |
| ACT-1027 | **Adequate; filing deleted** | D2-C is GREEN at marginal 0. `assert_balanced` excludes −1, the stop. D2-R is GREEN. U-R3a and U-R3b went RED, then GREEN, and U-R3c is GREEN before and after. W-M reads exactly 1, and its consuming-arm twin balances, so the residual is ACT-1026's |
| ACT-1023 | **Condition met; filing deleted** | C-C2′ is GREEN at V1 and V2 (tail file 12/12) |
| ACT-1021 | **Correction adequate; filing deleted after K4 step 4** | Tail file 12/12: C-C2, C-C1c and C-IR's reuse leg are GREEN. A-T, A-V, F1, MS-P8, 0810 and the S121 binder-slot families are GREEN |
| ACT-0974 | **Adequate; filing deleted after K4 step 1** | `string_primitive_value_discharge` 10/10 at V2. Neither review found a blocking issue. The `stdlib_conformance` route (`Display.show` on a String) is K4's |

**Uncommitted delivery.** None of these corrections is committed. The
deletions are valid only in the change-set that commits the corrections.
If a correction does not land with its deletion, QA re-files it. The filings
were untracked, and this record keeps each one's observation and
attribution:
- [intake](#act-1023-and-act-1024--intake-2026-09-30);
- [attribution](#attribution-2026-09-30);
- the V1 record's
  [D2](#act-1024--v1-record-and-the-w-m-ruling-2026-09-30).

**V2 observers.**

- **Dump placement: conforming.** The one added increment sits at the head
  of `block2`, which dominates the mutate block and the grow block and lies
  off the copy path. Each in-place path therefore gets exactly one increment,
  and the copy path gets none. That is §13.7's per-path rule: a `Borrowed`
  source retains on mutate and grow. The correction delta's "one per block"
  was QA's over-specification of placement, and the per-path condition
  replaces it. The toggle-off and control dumps are identical to V1's.
  - **Limit.** The dump covers W-P's `main::f` only. The per-branch matrix is
    `dev`'s unit tier (§13.5 COW-cores row). Which branch each armed cell took
    at run time is not observed.
- **L8: refuted as a fault lead.** Two earlier claims are withdrawn: that
  "L8 is evidenced at unit only" because its e2e shape faults, and L8's
  RED-to-GREEN detection row in the approved R3 delta. `dev` measured at CLIF
  that the design shape never reaches the in-place core, and the CLIF is
  identical before and after the fix.
  - The re-pinned cell is a **negative leg** with no detection authority. A
    name-keyed claim would emit the same CLIF in that shape.
  - **Site keying is structural by representation.** A claim is a node
    address, and `holds_consuming_claim` compares addresses. The return-COW
    issuer's unit pins which node it inserts. No e2e cell is allocated.
- **Goldens and public API: maintenance checks.** Both are immutable after
  checkpoint A: no S122 re-baseline, and any K4 diff is intake.
- **Absolute counts: diagnostic only.** The ACT-1028 halves and the W-M twin
  read absolute allocations on no-prelude `--run --no-cache` children.
  - They can be read because W-M's control in the same regime is 2/2, a zero
    ambient.
  - They carry no acceptance authority. ACT-1028's S123 RED must be a
    marginal pair with a balanced one-difference comparator.
  - ACT-1028 shows **no count change** at V2.
- **Cell limits, preserved.**
  - D2-C shows only that the arm forwards transparently; its control leaks
    ACT-1028's block.
  - W-M pins ACT-1026's residual.
  - Unarmed balance is not evidence for these faces.

**Review dispositions.**

- **R1: an unmeasured lead, filed as
  ACT-1029 (closed).**
  - **Mechanism, predicted.** The `binder-name-underkey` class, in the alias
    map of `compute_last_uses` (`crates/cranelisp-backend/src/heap.rs`). An
    alias binder that reuses a live alias's name overwrites its root. The
    original root's last use can then move earlier, so an in-place COW or a
    consuming claim acts under a live view.
  - **Face, predicted:** use-after-free.
  - **Not a regression.** The `let` edge has carried the overwrite since
    S103. The match edge is new, and at HEAD its base shape already faults.
    A-T and A-V discriminate the base shape only, so the delivered correction
    is narrower than a scope-correct map. It is not an ACT-1021 acceptance
    condition.
  - **Probe declined in S122.** This adequacy does not need it. R1 joins
    L2–L10 in the Phase 5 → 6a presentation for a decision to probe or carry.
    A reproduction is memory-unsafe intake returned to the user.
  - `dev` has already corrected the source comment. `design`(backend) owes
    the matching §13.3 correction.
- **R2: truthful grade (`sprint`'s choice).**
  - The claim-issuer restriction is **asserted**, with the falsifier "a write
    to `consuming_claims` outside its two issuers".
  - "No retain-less `Borrowed`" is **structural**: it is a unit variant.
  - The backend memory already states both. `arch` (R14, R22) and
    `design`(backend) (§13.7) align. No census or detector is allocated.
- **A1.** V2 is the retained record for every allocated e2e family,
  including the R14 falsifier cell W1. K4's full run is the retained record
  for the backend lib tier.
- **A2.** V2 purged the caches and ran every armed cell `--no-cache`.
  Satisfied.
- **A3.** Routed to `design`(backend).

**Carried and unchanged.**
- ACT-1026: D1-M and D1-L are RED at marginal 1, and W-M is pinned at 1.
- ACT-1028.
- Leads L2–L7, L9 and L10 remain unmeasured.
- ACT-0974's `dev` leads. K4's goldens and `stdlib_conformance` are the
  `Inline`-row lead's next observation.
- `dev`(primitives)' fixture debt, A3.

**Owner handoffs.**

| Owner | Item |
|---|---|
| `design`(backend) | §13.3: "a false alias only turns an in-place site into a copy" and "Also closed, by prediction" need R1's qualification. §13.7: the grade to R2. Status text for ACT-1021, ACT-1024 and ACT-1027 (V2 and review are done). Delink the deleted ACT-1024 and ACT-1027 in `ownership-codegen.md` and `transitive-drop-glue.md`. Review A3 |
| `arch` | Regrade R14 and R22 per R2. Repair R14's retired symbol and its link to a deleted filing (`safety-invariants.md`) |
| `dev`(backend) | Finish the comment repairs in progress, including U-R3a's pre-fix wording |
| `test`, after the commit | `fixed=` on the ACT-1024 cells and on D2-C and D2-R, with ACT-1027's prose in the past tense. ACT-1021's and ACT-0974's cells take `fixed=` when QA deletes those filings |
| `sprint` | ACT-1029 in the Phase 5 → 6a presentation. `s122-closure.md`'s ACT-0974 status (`design`'s observation) |

#### Final test visit (K4) — settled delta (2026-09-30)

One `test` visit completes Phase 5's evidence. It adds no new cell and no
re-baseline.

**Preconditions, which `sprint` confirms before dispatch:**
- the owner repairs above have landed, as have the K3 owner records that do
  not wait on a commit sha or on step 5;
- the document checker reports 0 findings;
- the tree is the one to be committed. Record HEAD, the tracked-diff digest
  and the untracked list. Any later change other than `fixed=` stamps and
  past-tense test comments invalidates the visit.

Start by purging the seven git-ignored caches of the
[clean-cache condition](#act-1021-amendment--final-intake-2026-09-30),
recording the listing before and after.

| Step | Command or action | Pass | Class |
|---|---|---|---|
| 1 | `cargo nextest run --no-fail-fast` | The only REDs are ACT-0976's cell, ACT-1018's exemplar exact-balance cell, and D1-M and D1-L at marginal 1 (ACT-1026). A worker RED may recur (ACT-1025), and so may a 0694 member (K10). Everything else is GREEN, and in particular: `string_primitive_value_discharge` and `stdlib_conformance` (ACT-0974 composition); the tail file; the ACT-1024 cells, with W-M at exactly 1; D2-C and D2-R; A-T and A-V; the ownership families; both golden lanes, whose files also match `checkpoint-A.sha256`; `public_api_relocations` (+0/−0); `mode_gating_guard`; the ACT-1004 cells; `citation_drift`; `role_wiring`; the backend lib tier | Acceptance gate |
| 2 | `bash tests/scripts/run-agent-lane.sh` | All pass | Acceptance gate |
| 3 | `python3 tests/plan/spec_link_check.py`; `python3 tests/plan/spec_coverage_reconcile.py --mode check`; `python3 .agents/tools/check_documents.py --root . --config standing-documents.toml` | 0 mis-cited; 0 unresolved and 0 cleared; 0 findings | Maintenance |
| 4 | REPL §16.5 replay, in a bare REPL from `test`'s own scratch directory. It follows the current [REPL programmatic-use](../../repl/spec/16-test-discovery.md#165-programmatic-use) example and the transcript in section 3 of `.local/s122-0974-test-result.md`: the definitions, `(run-all)`, `(run-matching "pa")`, the redefinition, a second `(run-all)` and `safe-div`. Run it once with `CRANELISP_RC_DEC_CHECK=1` and once unarmed | Both runs give the example's documented outputs with no allocator report and a clean exit | Safety fence (ACT-1021's abort) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| 5 | `DEMO_FAST=1 ./repl/showcase memory-lifecycle` | A clean replay whose closing note matches `live +0` | Acceptance for 0914's mirror |

- **Step 4's limits.** The redefinition and `safe-div` legs are observed for
  the first time. A failure there that is unrelated to tail forwarding is new
  intake and does not reopen ACT-1021. The armed run discriminates; the
  unarmed run was intermittent before the fix, so its pass is weak.
- **Stops.** Report to QA without re-baselining or re-running to green if any
  of these occurs:
  - an unexpected RED;
  - a D1 value other than 1, or W-M other than 1;
  - a golden or API diff;
  - a checker finding;
  - a replay abort or allocator report.
- **Not allocated:**
  - the R1 probe (ACT-1029);
  - the L-leads;
  - HEAD runs;
  - `--link` or REPL twins of the backend cells;
  - a separate V2 family run, because step 1 covers it.
- **QA after the visit:**
  - delete ACT-1021 if step 4 passes;
  - delete ACT-0974 if step 1's ACT-0974 cells and `stdlib_conformance` pass;
  - delete 0914 if step 5 passes;
  - make the adequacy judgment for the Phase 5 → 6a presentation.

  All four acts are done; the [record](#final-test-visit-k4--record-and-phase-5-adequacy-2026-09-30)
  follows.

#### Final test visit (K4) — record and Phase 5 adequacy (2026-09-30)

**Judgment: adequate. Every settled step passed, and no stop fired.** Phase 5's
evidence is complete for the approved scope. This judgment does not accept
what ships and does not advance the phase. Both are the user's decisions.

**Basis.**
- **Tree.** HEAD `e4062202` plus the uncommitted tree: tracked diff
  `2ee0d8f3…` (182 files) and untracked list `c00226be…` (29 files).
  - Both digests match at the start and end of `test`'s visit.
  - They also match before and after the coordinator's run of steps 2 and 5.
- **Goldens.** `1e461dac…`, equal to checkpoint A.
- **Tools.** rustc 1.99.0-nightly `0e29c21d9`, cargo-nextest 0.9.140 and
  cargo-public-api 0.52.0.
- **Records.** The logs are in `.local/s122-final-k4-test/`. The reports are <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-final-k4-test-result.md` for steps 1, 3 and 4, and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-final-k4-local-completion.md` for steps 2 and 5. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **QA's part.** QA read the logs and ran no Cargo command, replay or probe.

| Step | Executor and binary | Observed | Class | Result |
|---|---|---|---|---|
| Purge | `test`, with the V2 helper | The seven targets were already absent. Step 1 then rewrote all seven, 269 files in total, all git-ignored | Maintenance | Condition met |
| 1 Full suite | `test`; `target/debug/cranelisp` `25f57cbe…` | 6514 run: 6510 pass, 4 fail and 1 skipped (the `#[ignore]` perf benchmark). 123.6 s after a 24 s build | Acceptance | Pass | <!-- doc-check: literal reason="Build output path named on purpose" -->
| 2 Agent lane | The coordinator, because the delegated host refused the command. The launcher rebuilt `target/agent/debug/cranelisp` as `d2df00fb…` | 81/81 | Acceptance | Pass | <!-- doc-check: literal reason="Build output path named on purpose" -->
| 3 Checkers | `test` | `spec_link_check`: 2705 OK, 0 mis-cited, 13 skipped. `spec_coverage_reconcile`: 0 dead, 0 unresolved, 0 cleared. `check_documents`: 516 documents, 0 findings | Maintenance | Pass; superseded by the record edits (below) |
| 4 §16.5 replay | `test`; `25f57cbe…`, from new scratch directories with every inherited `CRANELISP_*` variable cleared | Armed and unarmed: the documented outputs, including the first observation of the redefinition and `safe-div` legs. Empty stderr, exit 0 | Safety fence | Pass |
| 5 Memory demo | The coordinator. The showcase's `cargo build` rebuilt `target/debug/cranelisp` as `cae398e0…` from the same tree | Replay complete, with no fault text in the log. The closing `/mem (Box "boxed")` reads `allocs +2 deallocs +2 bytes +0 live +0` | Acceptance for 0914's mirror | Pass | <!-- doc-check: literal reason="Build output path named on purpose" -->

**Step 1's REDs.** Each traces to an open filing, and each value is unchanged:
- ACT-1018, the exemplar's exact-balance cell: 51 retained.
- ACT-1026, D1-L and D1-M: marginal 1 each. Control 2/2, subject 2/1, both
  exit 2.
- ACT-0976: marginal 2.

No ACT-1025 worker RED and no 0694 member recurred.

**Named GREEN cells in step 1:**
- `string_primitive_value_discharge` 10/10 and `stdlib_conformance` 17/17;
- the tail file 12/12 and W1;
- `cow_result_consumed_in_frame` 4/4, with W-M exactly 1;
- D2-C and D2-R; A-T and A-V;
- the ten ownership families and `ownership_fences` 38/38;
- both golden lanes;
- `public_api_relocations` 3/3. The public API is +0/−0, and the baseline
  files have no diff;
- `mode_gating_guard`, the ACT-1004 cells, `citation_drift`, `role_wiring`
  and `marginal_harness_capability` 3/3;
- the backend lib tier 616/616.

**Limits.**
- **Step 5's binary.** It is not step 1's. The tree digests match, so no
  source changed. The hash difference is attributed to the build invocation;
  that attribution is not measured.
- **Step 5's exit status.** The coordinator recorded it. The log itself ends
  with the player's `[demo complete]`.
- **Step 4's unarmed pass is weak**, as planned. The armed run is the one that
  discriminates.
- **Post-V2 production source.** `test` did not verify that `dev`'s post-V2
  repairs are comment-only (source digest `0930785c…`; V2 recorded
  `54457188…`). Step 1 re-observed every allocated backend family on the
  current source, so the backend acceptance does not rest on that claim.
- **ACT-0974's `Inline`-row lead** remains an unallocated lead. The unchanged
  goldens and the GREEN `stdlib_conformance` are consistent with it, but they
  do not prove it.

**Dispositions (QA, 2026-09-30).** QA verified each against the logs first.
- **ACT-0974 deleted.** In step 1, its ten cells and `stdlib_conformance`
  17/17 pass.
- **ACT-1021 deleted.** Step 4 passed, armed and unarmed.
- **0914 deleted.** Step 5 replayed clean, and its closing note reads
  `live +0`.
- **ACT-1022**, QA's lead, now cites this record instead of ACT-1021.
- **Commit coupling.** The corrections behind ACT-0974 and ACT-1021 are
  uncommitted, as is 0914's `handle_mem` change and its mirrors. These
  deletions are valid only in the change-set that commits them. If a
  correction does not land with its deletion, QA re-files the filing from the
  [retained record](#retained-records-of-the-deleted-filings). Satisfied: the
  corrections and deletions landed together in `88bbbd12`.

**Tree currency after the visit.** QA's deletions and plan edits change
Markdown records only, and so do the owner link repairs below. No compiled,
executed or fixture input changes, so steps 1, 2, 4 and 5 stand. Step 3 does
not: the committing tree must again show 0 findings from its three checkers.
The document checker is also the project gate that `citation_drift` runs.
`test`'s `fixed=` stamps and past-tense test comments have the same standing,
as the settled delta allows.

**Owner link repairs before the commit.** The deleted filings leave three
links that other owners hold:

| Owner | Site | Link |
|---|---|---|
| `design`(backend) | `design/backend/ownership-codegen.md` §13.3, the status paragraph | ACT-1021 |
| `design`(backend) | `design/backend/non-concrete-release-contract.md`, the class paragraph | ACT-0974 |
| `sprint` | the S122 candidate inventory (Git history), row 0914 | 0914 |

Each owner either points the link at this record or states the ID
unlinked. After the deletions, the document checker reported exactly these
three links and nothing else.

**Observations (no gate).**
- **The demo narrates 0913 as open, and the replay refutes it.**
  - `repl/demos/memory-lifecycle.demo` lines 60–72 and 80 present the
    residual-type-parameter release as a live defect.
  - In step 5, the two unannotated `(Err "boom")` turns moved `allocs` and
    `deallocs` by +4 each with `live` flat, the same as the pinned twin.
  - 0913 was retired in S122. Its cell
    `residual_type_param_result_leak_0913::unannotated_result_turn_releases_like_its_annotated_twin`
    passed in step 1.
  - The repair is `test`'s, in three places:
    - the demo segment;
    - the demo's description in `repl/demos/AGENTS.md`;
    - that test's module doc, which is in the present tense, names 0914 as a
      live filing and has no `fixed=` stamp.
  - This is record maintenance, not compiler acceptance. It belongs with the
    K3 truthful-records pass.
- **In-place cache writers, extended.** Step 1 rewrote all seven purge
  targets. It adds `tests/fixtures/web_grid_corrupt/` to the in-place writers
  named in the
  [clean-cache intake](#act-1021-amendment--final-intake-2026-09-30), and it
  confirms the `examples/` and `exemplar/` writers in a full run. The intake
  remains a Phase 5 → 6a presentation item and blocks no compiler acceptance.

**For the Phase 5 → 6a checkpoint.** Decided by the user on 2026-09-30: the
checkpoint is committed as `88bbbd12`, and the residuals below carry under the
[checkpoint carries](#phase-5-checkpoint-carries-approved-2026-09-30). The
list is kept as the record of what was presented.
- **Blocks the commit (mechanical; no decision needed).**
  - The three owner link repairs above.
  - Then 0 findings from the document checker on the committing tree.
- **User decisions.** None is implied by this record.
  - Phase 5 acceptance and the 6a transition.
  - The commit of the change-set, which validates these deletions.
  - 0934's losing-branch cancellation face: carry it (K7) or do it in S122.
  - 0694 Class I: add it to the K10 carry.
  - ACT-1018: confirm the ordinary-leak rule's use at residual 51.
  - Probe or carry:
    - ACT-1019;
    - ACT-1020;
    - ACT-1022, an unreduced ordinary-leak lead (+2) with no approved carry;
    - ACT-1029, which is memory-unsafe intake if it reproduces;
    - leads L2–L7, L9 and L10.
  - ACT-0963 item 1, the stale intrinsics catalog wording. `sprint` chooses
    its disposition.
- **Unchanged approved carries.** ACT-1026 (D1 at marginal 1, W-M at 1) and
  ACT-1028, as ordinary leaks to S123.
- **Routing only.** The in-place cache writers (now carried as ACT-1032) and
  the stale 0913 narration, both to `test`.

##### Retained records of the deleted filings

ACT-1021 was never committed. The later S122 text of ACT-0974 and 0914 existed
only in the working tree; Git keeps their committed text. The durable facts:

- **ACT-1021: tail-call branch forward (`uaf`).**
  - **Symptom.** It was found running REPL §16.5's runner. After `(run-all)`
    and `(run-matching "pa")`, glibc aborted (`corrupted double-linked
    list`). The abort was intermittent unarmed and occurred on every armed
    run.
  - **Reduction.** Under `--run`, the armed check reported `STALE RC DEC …
    already freed and reclaimed` on a 40-byte block whose word at offset 16
    was 0. It failed only when the predicate rejected an element. The
    keep-every-element twins and the non-recursive twins balanced.
  - **Mechanism, confirmed by D1/D2 and C-PT/C-LT.** A heap loop parameter
    forwarded bare through an `if` or `match` branch of a self-tail argument
    got no protective increment, because `tail_flush_will_dec` admitted `let`
    frames only. The MS-P8 parameter flush then released it.
  - **Entry.** `dev`(backend), S114 MS-P8 (`f9435b37`). It adopted
    transitive-drop-glue §6's `Replace` row without extending the branch-tail
    increment of the older protect-then-flush contract (`b62576f9`).
  - **Coverage.** F1 aliased only `let` bindings, and no MS-P8 cell forwarded
    a parameter through a branch.
  - **Correction.** Ownership-codegen §13.3's branch-forward rule, keyed on
    slot ownership. It comes with the consuming-COW amendment and the
    match-binder alias correction, and ACT-1023 folded in.
  - **Evidence.** The
    [correction delta](#act-1021--correction-evidence-delta-2026-09-30), its
    gate record, V1, V2, and K4 steps 1 and 4.
- **ACT-0974: extern primary-entry convention (`rc-miscount`, with a `uaf`
  face).**
  - **F1.** The closure wrapper for any of the six only-read String externs
    (`str-len`, `str-eq`, `neq-string`, `starts-with?`, `ends-with?`,
    `contains?`) released an argument the consuming shim had already
    consumed. The cause was that `emit_d24_adaptation` read the declared
    `Borrowed` mode, not the realization. `main` then read a freed block.
  - **F2a, F2b and F3.** `string-identity` leaked one reference in three
    positions: over a temporary, as a function value, and returned from a
    user body.
  - **Entry.** Four backend paths each decided the extern reference
    convention from a different fact, because primitives invariant 8 and the
    ownership-inference ABI pin disagreed. Backend §7.6 already recorded F1
    as open, so this was as-built narrower than designed.
  - **Coverage.** No cell paired a primitive function value with a consuming
    shim, and no cell measured `string-identity` for balance.
  - **Correction.** The user-approved uniform convention: every `ExternShim`
    primary entry takes ownership of every heap argument, and a heap result is
    transferred owned.
  - **Not measured.**
    - The `--link` and REPL faces, because the emission is mode-independent.
    - The silent release-build use-after-free, which is asserted, not run.
  - **Evidence.** SI-1 to SI-6, the F1 pair and its controls, and K4 step 1.
- **0914: the `/mem <expr>` delta window.**
  - **Defect.** The window closed before the result release.
  - **Correction.** `handle_mem` now displays, releases and then samples, per
    result-owner §4.2.1 shape (a).
  - **Evidence.**
    - Q6 went RED, then GREEN.
    - The §3.7 interim clause and the demo's closing note were corrected.
    - K4 step 5 replayed clean.

#### ACT-1029 R1 probe — T0 control fault and redesigned delta (2026-09-30)

**Authority.** The user approved one probe of ACT-1029 before S122 close. It
is investigation only: no fix, carry, commit, phase or API decision.

**T0 (`test`, `.local/s122-1029-probe-test-result.md`; raw log <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-1029-probe-t0/nextest-run.log`).** The first pair nested an <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
inner `(match p [X X])` in the tail argument `(let [t …] alias)`.
- **Control** (`X` = `b`): stopped armed with `USE-AFTER-FREE` in
  `vec_push_copy(src)` on a buffer `vec_drop` had freed. No counters.
- **Subject** (`X` = `alias`): never ran. `MarginalPair` measures the control
  first and panics on a stopped child.
- The "control faults" stop fired. **R1 is neither confirmed nor refuted.**

**The first design was QA's error.** Both halves carried a `let`-wrapped tail
argument that forwards a binding the jump releases: leads L2 and L6 in
`design/backend/ownership-codegen.md` §13.3. So the pair was not marginal for
R1. Its "shared name alone" header and the `binder-name-underkey` class were
premature. The shared context was not checked against the lead list.

**The control's fault: intake
ACT-1030 (closed).**
The fault is observed. Its mechanism is a source-read **hypothesis**:
1. `compile_tail_self_call` arms `tail_arg_protect` only for a top-level `if`
   or `match` argument, not a `let`.
2. `protect_escaping_borrows_before_tail_jump` and `tail_transfer_slots` read
   only a bare top-level `Var`.
3. `t` is marked borrowed, because `operand_live_binding_root` traces
   `(match p [b b])` to `p`. So the `let` frame has no cleanup target, and
   `protect_return_value` adds no increment.
4. The `let` therefore yields `q`'s box, via `alias`, with no owned reference.
   The parameter flush releases `q`'s slot, and the next iteration's push
   copies from a freed buffer.
- **Consistent evidence.** Only `q` is a push source. A-T's subject makes the
  same tail call with a bare `alias`, and it was GREEN at K4 step 1.
- **Not R1.** In the control, the alias map credits the `let` body's `alias`
  to `q`, so the push copies.
- **Predicted pre-existing.** All three gates are unchanged from `e4062202`.
  This is not measured at HEAD.

**Redesigned delta for `test`: one visit, two cells.** Each cell is armed
(`CRANELISP_RC_DEC_CHECK=1`), runs `--no-cache` and asserts that both halves
exit 3 and balance. Under value semantics both halves compute 3. Every cell
is a **safety fence** for §12.3.1.

| Cell | Control | Subject | Expected | Seam observation (diagnostic) |
|---|---|---|---|---|
| **L6** (new file) | T0's control with one added owned binder: `(let [t (match p [b b]) u (vec-push [] 0)] alias)` | T0's control, byte-identical | Control balanced, exit 3. Subject stopped armed. Pair RED on the subject | CLIF of `go`: an RC increment on the `let` result before the jump in the control only |
| **R1** (rewrite of `tests/vec_push_match_binder_same_name_shadow.rs`) | Inner binder `b` | Inner binder `alias` | Control balanced, exit 3. Subject stopped armed or imbalanced. Pair RED on the subject | CLIF of `go`: the push calls the copy extern in the control and takes the in-place core in the subject. `CRANELISP_OWNERSHIP_TRACE` records `go`'s modes for both halves |

The R1 program moves the inner match out of the tail argument, into a `let`
whose value is an `Int`. The binder `k` is used, so the inner match cannot be
dropped:

```
(import [primitives [Pure add-i64 eq-i64 vec-len vec-push]])
(defn go [n p q]
  (if (eq-i64 n 0)
      (add-i64 (vec-len p) (vec-len q))
      (match q [alias
        (let [k (match p [X (vec-len X)])]
          (go (add-i64 n -1) (vec-push q k) alias))])))
(defn main [] (Pure (go 3 (vec-push [] 1) (vec-push [] 9))))
```

- **Why the R1 control is clean.** Its tail call is A-T's subject, with no
  `let`-wrapped argument.
- **Why the subject should fault.** The inner `alias` re-registers
  `alias → p`. The direct argument `alias` then credits `p`, so
  `(vec-push q k)` is `q`'s last use. The site takes the consuming claim, and
  the outer `alias` forwards `q`'s box unowned.

**Procedure.**
1. **Run each half on its own first.** Run all four as single armed
   `--run --no-cache` children of the current binary. For each, record the
   exit, any stop line and the counters, so no half is masked. Capture the
   CLIF and the trace from the same binary, changing only the environment.
2. **Keep the guard continuous.** The existing untracked cell stays the
   failing guard until the L6 cell is RED for its intended reason.
3. **Author the cells.** Then run them once:
   `cargo nextest run --no-fail-fast --test <L6 file> --test vec_push_match_binder_same_name_shadow`.

**Verdicts.**
- **L6 confirmed:** the control is balanced, the subject stops, and the seam
  differs as stated. The cell then takes
  `// defect: class=rc-miscount locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_tail_self_call found=S122 owner=/design`.
- **L6 refuted:** the control also stops. Stop, keep the existing cell as the
  guard, and report.
- **R1 confirmed:** the control is balanced, the subject faults, and the seam
  differs as stated. ACT-1029 is then memory-unsafe, and the cell takes
  `// defect: class=binder-name-underkey locus=crates/cranelisp-backend/src/heap.rs::register_alias found=S122 owner=/design`. <!-- doc-check: literal reason="Quoted defect-line locus token; a locus records where the defect lived" -->
- **R1 refuted:** the subject balances, exits 3, and its push calls the copy
  extern. The cell stays as a GREEN coverage cell with no `// defect:` line.
- **Stop and report**, with no in-visit redesign, if any of these occurs:
  - the R1 control faults (new intake);
  - the R1 subject balances with the in-place core;
  - `q` is not `Owned` in `go`'s modes;
  - a checker, golden or API diff appears.

**Not allocated:** the full suite, HEAD runs, stress, `--link` and REPL twins,
other L-leads, and the pure-parameter face `(go … (let [t 0] q))`. That face
is predicted to fault the same way; it is a question for `design`, not
evidence for this delta.

**After the visit.** A confirmed mechanism goes to `design`(backend), then
`dev`(backend). The fix-or-carry decision is the user's.

#### ACT-0974 extern entry convention — prepared evidence delta (2026-09-30)

**Status: binding.** On 2026-09-30 the user approved the semantic contract in
sections 2 and 4 of
`.local/s122-0974-prevention-arch-result.md`: <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- every `ExternShim` primary entry takes ownership of every heap argument;
- a heap result is transferred owned.

Intake and attribution are retained in the
[K4 record](#retained-records-of-the-deleted-filings).

**Committed and confirmed** (section 1 of `.local/s122-0974-test-result.md`, before any <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
behaviour change):
- SI-1 to SI-4 are RED with residual +1, and each pair has matching exits;
- SI-5 and SI-6 are GREEN;
- the two F1 REDs and their controls are unchanged.

SI-4 reached the builtin mapping through a test-local `Display`. That needed
`String` imported on both halves, and there was no testability blocker. The
remaining steps are the co-landed `dev` change, `review` per surface, and then
bounded QA adequacy.

**Governing authority.** Spec §12.3.1 items 1–2, and the approved convention
wording once `arch` applies it. Each cell is **acceptance evidence** for
§12.3.1 unless marked otherwise.

**Independent conditions (`test`).** Extend
`tests/string_primitive_value_discharge.rs`. Each new RED is a `MarginalPair`
with `CRANELISP_RC_DEC_CHECK` armed, and its control differs in one respect.
Commit each RED and observe it fail for its intended reason (residual +1)
before any `dev` change.

| ID | Condition | Plausible wrong outcome | Control |
|---|---|---|---|
| SI-1 (F2b) | `string-identity` called as a function value balances, with the argument live afterwards and the same exit | The wrapper leaks the argument (today), or releases it twice after the fix | The direct call |
| SI-2 (F2a) | `string-identity` over a temporary argument balances | The temporary is never released | The same call on a let-bound argument |
| SI-3 (F3) | A user body returning `(string-identity s)`, called directly with `s` live afterwards, balances | A protect on an owned extern result leaves a surplus reference | The same body returning `s` |
| SI-4 | `show` on a String through `Display` balances against the same program without `show` | The dispatch route emits through a path the derivation does not cover | The same program without `show` |
| SI-5 (twin) | An `Owned`-declared consuming extern (`str-concat` through `call2`) balances against its direct call | The uniform derivation changes a convention that was already correct | Direct call. GREEN before and after |
| SI-6 (twin) | The curried only-read shape `(call1 (str-eq s) t)` balances against its direct call | Auto-curry, which now reads the derivation, gains a release | Direct call. GREEN before and after |

- **Existing REDs.** `str_len_as_function_value_releases_its_argument_once` and
  `string_primitives_as_function_values_balance_against_direct_calls` flip to
  GREEN. Their two controls stay GREEN.
- **SI-4 testability.** SI-4 needs a free-standing fixture. The dispatch
  mapping is keyed as `("Display", "show", "String")`. If a test-local
  `Display` trait does not reach it, `test` reports that as a testability
  blocker to QA. Do not use `stdlib/`.
- **Retired condition.** The s117 CLIF witness
  `r2_alias_of_string_identity_has_production_clif_transfer` asserted the
  protect that is F3's leak, and it cited a §9.1 rule that does not exist.
  - QA reclassified it as a diagnostic observer.
  - `test` deleted it when SI-3 landed, since SI-3 carries the balance
    condition.
  - `r2_alias_of_string_identity_source_and_alias_all_modes` stays unchanged.

**Module evidence (`dev`, one co-landed backend and primitives change-set).**
The `arch` §5 item 7 list is the module contract:

- derivation rows per `Realization`;
- the wrapper CLIF pair;
- the direct `string-identity` convention;
- the `ExternShim` row of `call_returns_owned_reference`;
- the compile-fail case for a `Borrowed` parameter token;
- `string_identity` moving its owner.

The compile-fail case is the structural proof. Exhaustiveness over
`Realization` needs no test, because the compiler enforces it. The
trusted-base count is a maintenance check under the runtime-pair design, not
acceptance evidence.

**Maintenance and verification.**
- **Golden-CLIF re-baseline:** scoped to wrapper frames and `string-identity`
  callers. A changed frame outside that set is intake and blocks the "byte-identical
  elsewhere" claim.
- **Public-API guard:** +0/−0 on all seven crates is expected. A non-empty
  diff returns to the user.
- **Order:** `test` REDs, then `dev` (backend and primitives together), then
  `review` per surface, then bounded QA adequacy. No suite runs between the two
  `dev` surfaces.

**Not required.** No new runtime detector. No source-grep fence for `param_mode`
reads; the `arch` falsifier and review suffice unless the pattern recurs. No
`--link` or REPL twins; the emission is mode-independent, and K4's full run
covers composition.

**Implementation status (checked 2026-09-30).** Both halves are in the working
tree, uncommitted. QA re-ran nothing; the results are the `dev` and `test` logs
named here.

- **Backend half** (`.local/s122-0974-backend-dev-result.md`): 25 module rows, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  five planted faults each detected and restored, the crate gate 609/609, no
  new clippy warnings, and `CACHE_SCHEMA_VERSION` 30 → 31 (value-only).
- **Primitives half** (`.local/s122-0974-primitives-dev-result.md`, patch <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  sha256 `d22a316e…9b762`): 102/102, red first for the intended reason
  (`red-staged.log`), five planted faults detected in both directions
  (`plants.log`), no new clippy warnings.
- **Co-landed binary.**
  - Backend and primitives crates 711/711.
  - `string_primitive_value_discharge` 10/10: SI-1 to SI-4 and the two F1
    cells flipped GREEN; SI-5, SI-6 and both controls stayed GREEN.
    `test` re-observed 10/10 on a later build of the same source
    (`.local/s122-tail-test/pre-fix-final.log`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - `s117_ownership_witnesses` 8/8, `cache` 72/72 under schema 31, and the
    adjacent ownership and builtin binaries 357/357.
  - **Goldens:** both lanes pass with no changed frame, so the backend's
    golden-scope exception did not arise and nothing was re-baselined. The
    "byte-identical elsewhere" claim holds for the two corpora.
  - **Public API:** +0/−0 on all seven crates, recorded as verification
    evidence.
- **Review.** `review`(primitives) released the half to QA adequacy with no
  blocking finding (`.local/s122-0974-primitives-review-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - **R1 (required): done.** `design`(primitives) removed the two false
    "pending implementation" notes from `design/primitives/primitives.md` and
    `design/runtime/s119-typed-consume-funnel.md` after checking source
    (`.local/s122-0974-primitives-currentness-result.md`). The removal belongs <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
    in the ACT-0974 change-set.
  - **A1, classification.** The structural grade rests on the representation:
    `AbiHandle` is implemented for `i64` and `Owned` only, and the declaration
    macro bounds every shim argument and result on it. The compile-fail case
    `declarations/ui/borrowed_shim_token.rs` proves that bound in both
    directions (plants P4 and P5). The implementing-set pin in
    `abi_facts/tests.rs` is lexical and is a **maintenance check**, kept
    because it cheaply catches a third kind; it is not an instrument of the
    structural grade. `arch`'s register row should grade on that basis.
  - **A2, claim limit.** "E0277 is the sole error" was observed once, in the
    P5 capture. The standing test asserts only the E0277 substring, which still
    discriminates, because the substring appears only when the real macro
    enforces the bound. The sole-error property is not continuously measured.
  - **A3 and the `dev` observation, intake.** The pre-existing fixture
    `declarations/ui/typed_shim_body_mismatch.rs` keeps a stub
    `PrimitiveDef.name: String`, so it would fail with E0283 even with a
    matching body, and its negative leg is unproven. Its positive leg still
    requires the real macro's body-type check, so the residual is low. It is
    a maintenance-check debt of `dev`(primitives), not an ACT-0974 condition:
    one shared `include!`d stub for both UI fixtures converges the mirror and
    proves both negative legs. `sprint` schedules it inside the open change-set
    or places it in the Phase 5 → 6a presentation.
- **Open steps.** `review`(backend), consolidated with ACT-1021 by `sprint`,
  then bounded QA adequacy of the pair, then K4, which runs the remaining
  unmeasured composition (`stdlib_conformance`, where `Display.show` on a
  String reaches `string-identity`, and the full suite).
- **Leads from `dev`(backend), not allocated:** the guarded shallow release in
  the wrapper, the curried extern's by-name `Linkage::Import`, and the
  `Inline` row now consuming on the family-target and bare-`Var` paths. The
  last is falsified by a changed frame at an inline-arm call; the unchanged
  goldens and the 357 adjacent cells are consistent with it but do not prove
  it. K4 is its next observation.

#### ACT-1021 — tail-call intake (2026-09-30)

**Status: fix approved (2026-09-30).** The user chose "test and fix now":
establish D1/D2 after the ACT-0974 pair, then correct the confirmed mechanism.
The [correction delta](#act-1021--correction-evidence-delta-2026-09-30)
governs.
The [K4 record](#retained-records-of-the-deleted-filings) retains ACT-1021's
observation and attribution.

- **Symptom, confirmed** (safety fence, spec §12.3.1). The committed pair in
  `tests/tail_call_branch_consumed_let_binder.rs` has a RED subject and a GREEN
  control. The canonical REPL §16.5 runner aborts in glibc. That example's
  redefinition and `safe-div` legs are not observed.
- **Mechanism, confirmed** by D1 and D2 on 2026-09-30
  ([gate record](#gate-record-2026-09-30)). A heap loop parameter forwarded
  bare through an `if` or `match` branch of a self-tail argument gets no
  protective increment. `tail_flush_will_dec` admits `let` frames only, and
  the MS-P8 parameter flush then releases it. The freed value is the parameter
  `lines`, not the `let` binder `pair`.
- **Coverage attribution.** The F1 family aliases only `let` bindings. The
  MS-P8 cells forward no parameter through a branch. The D1 cell is the
  missing condition.
- **Fix evidence.** The
  [correction delta](#act-1021--correction-evidence-delta-2026-09-30)
  replaces the intake's proposal. The intake left the in-place-COW-exempt row
  unprotected, which the design shows is a use-after-free.
- **Companion lead.**
  ACT-1022
  is P1, a +2 ordinary leak with no recursion. It is recorded without
  investigation.

#### ACT-1021 — correction evidence delta (2026-09-30)

**Status: binding for the approved fix. The gate passed on 2026-09-30
([gate record](#gate-record-2026-09-30)). The branch-forward rule is built and
regressed C-C2, so acceptance waits on the
[consuming-COW amendment](#amendment--the-consuming-cow-argument-2026-09-30).**
The rules are `design/backend/ownership-codegen.md` §13.3, "The branch-forward
rule" and "The consuming in-place COW argument". No public-API change or phase
transition is implied.

**Hypotheses, each decided by named cells:**

- the parameter mechanism: D1/D2;
- the slot-ownership key, replacing the intake's "released at the jump" key:
  C-PT and C-LT;
- the COW-exempt consequences: C-C1 and C-C2.

**Why the key changed.** QA verified the design's two rows in source at
`e4062202`, reading `tail_flush_will_dec`, `tco_slot_disposition`,
`param_flush_exempts_inplace_cow` and `tco_promoted_borrowed_params`. In
`(recur v (if c v w))`, the top-level move takes `v`'s reference, and today's
increment on the branch copy exists only because `tail_flush_will_dec`
ignores transfers. A release-keyed increment would drop it. In
`(go (if c p q) (vec-push p 1))`, the COW's `p` is the last use, so an
unprotected branch copy shares a box that is pushed in place.

**Instrument.** Each cell is a `MarginalPair` armed with
`CRANELISP_RC_DEC_CHECK` (spec §12.3.1). The subject and control differ in one
respect, and their exits match. The failure class is use-after-free, so the
armed stale-release check and the computed result are asserted. A leak count
alone is not enough.

**Independent conditions (`test`).** One visit, on the co-landed ACT-0974
binary, before any ACT-1021 `dev` change. Commit every cell.

| ID | Condition | Plausible wrong outcome | Control | Before the fix | Class |
|---|---|---|---|---|---|
| D1 | The filed loop with no `let` binder: a heap parameter forwarded bare through the `else` of an `if` tail argument balances | The flush frees the forwarded parameter | The same loop with `keep=true` | RED | Acceptance |
| D2 | The committed subject with a fresh `else` value balances | The `let` binder, not the parameter, carries the fault | The committed control | Balanced | Diagnostic observer (attribution) |
| C-PT | A heap parameter moved by its own top-level `Var` and also forwarded, on the taken branch, into another slot balances | A release-keyed increment skips it, so two slots share one reference | The branch yields a fresh value | RED | Acceptance |
| C-LT | C-PT with a `let`-bound heap value in place of the parameter balances | The fix deletes `tail_flush_will_dec` and loses the transfer-row increment | As C-PT | GREEN | Safety fence (F1 class) |
| C-M | A heap parameter forwarded bare by a constructor-pattern arm of a `match` tail argument balances | The match path misses the increment | The arm yields a fresh value | RED at HEAD (the gate's GREEN was a fixture that did not parse; repaired, subject 3 and control 2) | Acceptance |
| C-C1 | Branch first, `(go (if c p q) (vec-push p 1))` with `p` taken, balances | The in-place push shares `p`'s box with the branch copy | The branch yields a fresh value | RED | Acceptance |
| C-C2 | COW first, `(go (vec-push p 1) (if c p q))` with `p` taken, balances | The increment leaks one reference | As C-C1 | Balanced | Safety fence; gates ACT-1021 acceptance |

- **Fixture property (C-PT).** The moved parameter's summary mode is `Owned`.
  `test` records it from `CRANELISP_OWNERSHIP_TRACE`. A `Borrowed` source
  measures lead L4 instead.
- **Detection.** C-LT and C-C2 have no pre-fix RED. Their twins, C-PT and
  C-C1, have the same shapes and fail on the same instrument. No planted fault
  is required.
- **Committed pair.** Retokened, not renamed (QA decision at the gate). The
  file and function names state behaviour that still holds and are cited by
  the filing and this delta; the module doc and the `// defect:` locus (the
  historical predicate `tail_flush_will_dec`) carry the confirmed cause.

**Gate before `dev`:**

- D1 RED for the intended reason and D2 balanced confirm the mechanism.
  Otherwise stop: QA re-attributes.
- C-PT RED and C-LT GREEN confirm the key. Otherwise stop: QA and
  `design`(backend) revisit the rule.
- No other prediction miss blocks, and QA records each one:
  - a GREEN C-M or C-C1 becomes a safety fence;
  - a RED C-C2 before the fix is new ordinary-leak intake.

##### Gate record (2026-09-30)

**Passed; the attribution is confirmed.** `test` ran every cell as an armed
`MarginalPair` on one working-tree binary carrying both ACT-0974 halves, twice,
with every verdict the same in both runs (`.local/s122-tail-test-result.md`; <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
final log `.local/s122-tail-test/pre-fix-final.log`, 24 run, 18 passed, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
6 failed). Each half's exit is asserted separately.

| Cell | Predicted | Observed | Class |
|---|---|---|---|
| Committed subject | RED | RED: `STALE RC DEC`, freed 40-byte block, payload@16 = 0 | Acceptance |
| Committed control | GREEN | GREEN, exit 1 | Control |
| D1 | RED | RED: `STALE RC DEC`, 40-byte block, payload@16 = 0 (the empty `lines`); its `keep=true` half balances | Acceptance |
| D2 | Balanced | GREEN, marginal 0 | Diagnostic observer |
| C-PT | RED | RED: `STALE RC DEC`, payload@16 = 1; trace `go: modes=[Copy, Copy, Owned, Owned]`, so the fixture property holds | Acceptance |
| C-LT | GREEN | GREEN, marginal 0 | Safety fence |
| C-M | RED | **GREEN**, marginal 0 | Safety fence (prediction miss) |
| C-C1 | RED | RED: `USE-AFTER-FREE: vec op vec_push_copy(src)` | Acceptance |
| C-C2 (`Consumed` base) | Balanced | GREEN | Safety fence |
| C-C2′ (`IntoResult` base) | — | RED: `STALE RC DEC` | Intake: ACT-1023 (deleted 2026-09-30) |
| W1 (separate file) | — | RED: `STALE RC DEC` | Intake: ACT-1024 (deleted 2026-09-30) |

- **Mechanism and key.** D1 RED with D2 balanced confirms the parameter
  mechanism; C-PT RED with C-LT GREEN confirms the slot-ownership key.
- **C-M.** The gate's GREEN was vacuous: the fixture did not parse, and both
  halves exited 1, the expected value. `test` repaired it
  (section 1 of `.local/s122-tail-cm-baseline-test-result.md`): it expects 3 and 2, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  fails on a planted parse error, is RED at HEAD and GREEN on the ACT-1021
  tree. It is an acceptance cell, not a fence.
- **C-C2.** The allocated `Consumed` fence balances as predicted. Its
  `IntoResult` twin, differing only in the base case, is a use-after-free,
  not the ordinary leak the gate rule anticipated, so it is new memory-unsafe
  intake rather than a C-C2 outcome.
- **Source provenance.** Another agent edited three `cranelisp-intrinsics`
  files between `test`'s two runs (rustdoc and one unit-test assertion). No
  code path on these programs changed, so the verdicts stand; the breach of
  serial editing is `sprint`'s.
- **Seam view.** The optional `CRANELISP_CODEGEN_DUMP=sel` was skipped; D1 and
  D2 already discriminate.
- **`// defect:` tokens adopted.** D1, C-PT and C-C1 carry the confirmed
  locus. C-C2′ and W1 carry `class=uaf` with an unattributed locus until their
  filings are attributed.

**Module evidence (`dev`(backend)).** Design §4 item 5 is the contract, with
two amendments:

- **Seam cells cover all four call paths** that reach
  `maybe_protect_tail_arg_alias`: `compile_if`, the wildcard arm,
  `compile_var_pattern_arm` and `compile_data_pattern`. The design counts
  three.
- **The borrowed, unpromoted "no increment" row pins emission only.** It
  makes no balance claim (L4).

Where the pre-fix code differs, the cells are written failing first.

**Conditions for QA adequacy after the fix:**

- **Flip to GREEN:** D1, C-PT, C-C1, C-M, C-C2′ and the committed subject.
- **Stay GREEN:** D2, C-LT, C-C2 and the committed control. C-C2 regressed
  under the branch-forward rule alone; the amendment below restores it, and
  no leak is accepted.
- **W1 is not an ACT-1021 condition.** It stays RED with the same face
  ([ACT-1024](#act-1023-and-act-1024--intake-2026-09-30)).
- **Existing families stay GREEN:**
  - F1, `tests/tco_tail_arg_alias_uaf.rs`;
  - MS-P8: `tests/ms_p8_conj_leak.rs`,
    `tests/msp8_param_flush_inplace_exemption.rs` and
    `tests/adt_wrapped_supersede_leak_0720.rs`;
  - escape-borrow, `tests/match_owned_temporary_scrutinee_0810.rs`;
  - the S121 binder-slot cells, `tests/same_form_rebinding.rs` and
    `tests/shadowed_param_reach_stale_rc_dec.rs`. They guard the change of
    `tail_jump_releases_binding` from name to slot.
- **Goldens (maintenance check).** The branch-forward rule changed no frame
  (`dev`, 2026-09-30). The amendment's attributed re-baseline scope is stated
  [below](#amendment--the-consuming-cow-argument-2026-09-30); any other changed
  frame is intake and is not re-baselined as acceptance.
- **Public API.** The guard reads +0/−0 on all seven crates, recorded as
  verification evidence. A non-empty diff returns to the user.
- **Cache.** No bump (design §14.2, frame-internal). ACT-0974's 30 → 31 bump
  lands in the same S122 window.
- **Final §16.5 replay (safety fence for the observed abort).**
  - **When:** after both corrections.
  - **What:** `sprint` replays the transcript run in section 3 of
    `.local/s122-0974-test-result.md` in a bare REPL, once armed with <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
    `CRANELISP_RC_DEC_CHECK` and once unarmed. The replay runs through
    `(run-all)`, `(run-matching "pa")`, the redefinition and second
    `(run-all)`, and `safe-div`.
  - **Pass:** the §16.5 outputs, no allocator report, a clean exit.
  - **Limit:** it is the first observation of the redefinition and `safe-div`
    legs. A failure there that is unrelated to tail forwarding is new intake
    and does not reopen ACT-1021.
- **Order:** the consolidated backend `review` of both corrections, then
  bounded QA adequacy.

##### Amendment — the consuming COW argument (2026-09-30)

**Governs:** `ownership-codegen.md` §13.3, "The consuming in-place COW
argument", and section 3 of `.local/s122-tail-cow-design-result.md`. It corrects <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
the reading of row 3 of
[transitive-drop-glue §6](../../design/backend/transitive-drop-glue.md#6-tco-replacementtransfer-predicate); the verdict table, the public API and the cache schema
are unchanged.

**Mechanism: confirmed at CLIF.** `test`'s seam view of C-C2 on the ACT-1021
tree (`.local/s122-tail-cm-baseline/seam/clif/cur-c2_consumed.go.clif`) shows: <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- the step block's `(vec-push p 1)` is the out-of-line copy call, not the
  in-place core;
- the jump releases `q` only, so row 3 still exempts `p`;
- the `IntoResult` twin releases `p` at the jump.

This discharges the design's §1 falsifier; `dev` need not rerun it. One limit
remains: the callee is identified as the copying push by its role as the
in-place core's fallback and by the computed values, not from a symbol map.

**Conditions:**

| ID | Condition | Plausible wrong outcome | Control | Before the amendment | Class | Owner |
|---|---|---|---|---|---|---|
| C-C2 | As above | The flush keeps exempting a copy-only site's slot | As above | RED, leak 3 (observed) | Safety fence; gates acceptance | existing |
| C-C1c | C-C1's step, `(go … (if c p q) (vec-push p 1))`, over C-C2's `Consumed` base, balances | Only the flush half lands, so the copy branch of a consuming site does not release its `Borrowed` source | The branch yields a fresh value; both halves compute 8 | RED (observed): marginal residual 1 block. One reference strands per step, all on `p`'s forwarded box. At HEAD the subject is C-C1's use-after-free | Acceptance | `test` |
| C-IR | An in-place self-tail loop with `IntoResult` flow, `(defn build [v i n] (if (eq-i64 i n) v (build (vec-push v i) (add-i64 i 1) n)))`, balances and still reuses in place | The producer drops its retention increment while the flush still releases the slot, or the reverse | The same loop with 0 steps; `reuse_hit` of subject minus control equals the step count (the setup pushes register in both halves) | GREEN (observed): balanced, reuse difference 5 over 5 steps | Safety fence | `test` |

- **Pre-amendment visit (2026-09-30).** `test` ran both cells three times on
  the ACT-1021 tree (`62c2cb79…`), with identical verdicts
  (`.local/s122-tail-cow-red-test-result.md`). Neither stop fired. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Metadata confirmed (QA).** C-C1c's `// defect:` line (`class=uaf`, the
  historical locus `tail_flush_will_dec`) stands, although it was not
  allocated: its subject reproduces C-C1's use-after-free at HEAD, and its
  current leak is the partial correction's face. C-C2′ carries the same locus,
  and C-C2 is recorded as the fence that gates acceptance.

- **Module evidence (`dev`).** Design §3 item 6 is the contract.
  - Each cell is observed failing first for its intended reason where the
    current code differs. That observation discharges detection, and
    plant (a) is not required.
  - Plant (b), in which the producer ignores the decision, is required,
    because C-IR has no pre-fix RED. Under it, the polarity cell and C-IR or
    C-C1c must go RED. Revert the plant afterwards.
- **Goldens (maintenance check, `test`).**
  - In L-B1, the only frames that may change are the six consuming self-tail
    push frames: `build` in `04_vec_cow_loop` and `08_adt_in_vec_projection`,
    `build-grid` in `f1_machinery`, `f2_contention` and `f3_inverted_search`,
    and `make-grid-helper` in `f4_sudoku`. The first scan listed only 04 and
    08. The [final intake](#act-1021-amendment--final-intake-2026-09-30)
    classified the other four from complete diffs.
  - Each diff may only remove the unique-block retention increment and that
    slot's flush release, and add the copy block's source release. That
    release is a `u0:14 (i64, i64)` import taking a null or `func_addr`
    element-release operand. SSA, block and import renumbering is incidental.
  - W0.b stays byte-identical.
  - Re-baseline those frames with attribution in the same change-set. Any
    other diff stops the change as intake.
  - The re-baselined corpus is ACT-1024's golden checkpoint A. It is taken on
    the binary that carries the alias correction.
- **After-fix run.** It is part 1 of `test`'s visit V1 in the
  [ACT-1024 delta](#act-1024--correction-evidence-delta-2026-09-30), which
  also records ACT-1024's pre-fix state on the same binary. It runs:
  - the tail file;
  - `tail_call_replaced_param_consumed_in_place.rs`, where W1 is expected
    RED with the same face;
  - the existing families listed above;
  - `ms_p8`'s `reuse_hit=3`, 0691 and 0695 cells;
  - `marginal_harness_capability`, `ownership_fences`, both golden lanes and
    `public_api_relocations`, which must read +0/−0.
- **Pass:**
  - C-C2 and C-C1c are GREEN;
  - every other cell holds the value in the conditions above;
  - the `dev` release gate is clean.
- **Harness exposure, not allocated.** D2 and the committed control expect
  exit 1, which is also what a rejected program returns. Both execute today:
  `test` measured `allocs` 10 and 9. So there is no current false GREEN. A
  parse-failure discriminator in `helpers::marginal` would be a maintenance
  check; it goes to the Phase 5 → 6a presentation.

**Leads, not allocated.** None of these is an ACT-1021 fix condition. Each
goes into the Phase 5 → 6a presentation for a decision to probe or carry. A
reproduction is new memory-unsafe intake for the user.

- **L2 and L3:** as `ownership-codegen.md` §13.3.
- **L4 (QA):** a borrowed, unpromoted parameter forwarded through a branch.
  - **As the design states it, the case cannot be built.** Design's C-borrowed
    forwards through a branch of its own tail argument, but that supersedes the
    slot, and FIXME 0720 then promotes it.
  - **The buildable variant** forwards the parameter into a different slot.
    Any slot receiving a branch is frame-owned (`Owned`, or promoted), and it
    is released at the next jump or at exit.
  - **Prediction, from source:** an over-release when that branch is taken,
    both today and under the rule.
  - **Refuted if** that shape balances armed.

#### ACT-1023 and ACT-1024 — intake (2026-09-30)

Two memory-unsafe REDs from the ACT-1021 gate visit, both in `Vec Int` loops
with no strings, closures or prelude. Each is an armed `MarginalPair` whose
control differs in one respect, and both halves report the same modes. Spec
§12.3.1 governs both.

| Filing | Cell | Shape | Observed before the ACT-1021 fix |
|---|---|---|---|
| ACT-1023, deleted 2026-09-30 (C-C2′) | `tail_call_branch_consumed_let_binder::inplace_push_before_a_branch_forward_into_the_result_balances` | Step `(go … (vec-push p 1) (if c p q))`, `c` true, base case nesting both slots (`IntoResult` flow) | Subject stopped by `STALE RC DEC`; control exits 7, balanced. The `Consumed`-base twin balances |
| ACT-1024, deleted 2026-09-30 (W1) | `tail_call_replaced_param_consumed_in_place::param_replaced_by_a_fresh_value_then_pushed_in_place_balances` | `Owned` parameter replaced by a fresh vector at the self-tail call, then `(vec-len (vec-push p 0))` at the base case | Subject stopped by `STALE RC DEC` on the 40-byte, length-2 pushed vector; control (`p` forwarded to its own slot) exits 2, balanced |

**Regression or existing failure: predicted existing, not yet measured.**

- **Source read.** The binary carried both ACT-0974 halves. Neither half
  changes the emission of these programs:
  - `vec-push` and `vec-len` are `user_inline` and are intercepted by
    `compile_builtin_fn_call`'s vec-op arm before any ACT-0974 path; that arm
    and `compile_vec_op` are unchanged apart from one comment;
  - the user-call convention maps `Owned`/`Borrowed`/`Copy` to
    `Consume`/`Borrow`/`NoReference` exactly as the old `param_mode` read did;
  - return protection now keys `BuiltinFn`, but an `Inline` arm derives
    `OwnedUnverified`, the same "not transferred" answer as before;
  - the primitives half is String-only.

  No other working-tree change reaches codegen: `cranelisp-types` changes are
  comments only, and the `src/` changes are session and scheduler code.
- **Grade.** Asserted, with a named falsifier. If either subject balances on a
  binary built from HEAD `e4062202` with the same cells, it is a regression
  from the working tree. It then blocks ACT-0974 adequacy and returns through
  `review`(backend) to `dev`, and it is not a carry candidate.

**Mechanism: unattributed; hypotheses to test.** Both faces involve an in-place
`vec-push` on an `Owned` parameter. The COW site's in-place decision reads the
typecheck-published escape fact of its `Apply` (`cow_retains_reused_gate`:
`Some(false)` means no retain, so a unique box is mutated in place).

- **ACT-1024.** The base-case push reuses `p`'s box, `vec-len` then releases
  the temporary, and the frame's exit release of `p` is still emitted. That is
  two releases of one box. The subject and control differ only in the tail
  argument, so the hypothesis is that the escape fact or retain verdict at the
  base-case push depends on whether `p` is forwarded to its own slot.
  - Measured nearby: returning `p`, and nesting `p` into a new vector, both
    balance; base cases that only read leave `p` `Borrowed` and balance.
- **ACT-1023.** In the `Consumed` twin the step push copies: `reuse_hit` is 2
  against the control's 8 (`.local/s122-tail-test/probe-c-c2-bases.log`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  Hypothesis: with `IntoResult` flow the step push reuses `p`'s box in place
  although the sibling argument `(if c p q)` still forwards `p`. The branch
  forward then hands the same box to a second slot without an increment,
  which is ACT-1021's missing increment on a box already mutated.
- **What the ACT-1021 fix may do to ACT-1023** (source-read prediction). The
  fix adds the increment on that forward, which removes the stale release. If
  the in-place reuse stays, both slots hold one mutated box: the subject
  computes 10 instead of 9, and a copy on the next iteration can strand one
  reference. So the cell is expected to stay RED with a different face. GREEN
  would refute the in-place hypothesis.

**Bounded attribution evidence (QA, diagnostic observers, not committed).** One
Cargo window after `dev`(backend) releases and after `test`'s after-fix visit:

1. **HEAD control.** Build HEAD `e4062202` in a scratch export outside the
   working tree with its own target directory, copy in the two untracked test
   files, and run both files. It decides regression against existing failure
   for every RED in them.
2. **Seam view.** `CRANELISP_CODEGEN_DUMP` of `go` on the after-fix binary:
   - ACT-1024: subject against control. The hypothesis predicts a retain
     before the base-case push in the control only, or an exit release of `p`
     in the subject only. It is refuted if the base-case blocks are identical.
   - ACT-1023: the `IntoResult` subject against its `Consumed` twin. The
     hypothesis predicts a retain before the step push in the `Consumed` twin
     only. It is refuted if the step blocks are identical.
3. **Blast-radius siblings,** one armed run each on the after-fix binary:
   - ACT-1024 without recursion: `(defn f [p] (vec-len (vec-push p 0)))` on a
     fresh vector. A RED widens the face to every function that pushes onto an
     owned parameter and consumes the result in its frame;
   - ACT-1023 without the branch: step `(go … (vec-push p 1) p)`. A RED means
     the fault does not need a branch forward and is not ACT-1021-adjacent.

**Disposition path.** Both are memory-unsafe, so neither is carried without the
user's decision. After the evidence above, QA presents each with its
attribution and one of these recommendations:

- **Regression:** fix before ACT-0974 lands; not a carry.
- **Existing, one seam, size S:** fix in S122 like ACT-1021.
- **Existing, wider or unattributed:** carry to S123 with the RED committed and
  disclosed, as a memory-unsafe carry needing the user's approval.

##### Attribution (2026-09-30)

The bounded evidence ran (sections 2–3 of `.local/s122-tail-cm-baseline-test-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
QA added armed siblings on the ACT-1021 binary and on the HEAD `e4062202`
export (`.local/s122-tail-cow-qa/`). Neither fault is a regression. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **ACT-1023 (C-C2′) is ACT-1021's mechanism.**
  - QA's in-place hypothesis is refuted. Both twins emit the same copying step
    push at both revisions.
  - At HEAD the twins differ only in `p`'s release at the jump. The
    `IntoResult` release frees the copy that was forwarded bare, and in the
    `Consumed` twin the exempt skip masked the fault.
  - The branch increment makes it GREEN, computing 9. The no-branch sibling
    balances at both revisions.
  - **Disposition:** it folds into ACT-1021 as a correction-flip cell. `test`
    moves its `// defect:` locus to C-C1's. QA deletes the filing when the
    after-fix run shows C-C2′ GREEN. It leaves the K4 expected-RED set.
- **ACT-1024 (W1) is an existing fault at one seam, with a wide face.**
  - **Face.** An in-place `vec-push` at the last use of a frame-owned `Var`
    binding releases one box twice when the result stays in the frame. The
    binding may be a parameter or a `let` binding. Faulting shapes, each RED
    armed at HEAD and now, freed (40, 2):
    - `(defn f [p] (vec-len (vec-push p 0)))`;
    - `(let [v (vec-push [] 1)] (vec-len (vec-push v 0)))`;
    - `(let [v (vec-push [] 1) w (vec-push v 0)] (vec-len w))`.
  - **Unarmed it is silent:** the last shape exits correctly with
    `allocs=deallocs=2`. So a balance-only cell cannot see it.
  - **Control.** The same shape with a later use of the source takes the copy
    path and balances: `(add-i64 (vec-len (vec-push p 0)) (vec-len p))` exits
    3 with 3/3. The W1 control and C-C2's base case are copy-path controls of
    the same kind.
  - **Seam (CLIF, `f` and the `let` shapes).** The mutate branch forwards the
    source box with no retention increment (`Borrowed`, `retain_reused =
    false`, because `escapes = Some(false)`). The frame then releases both the
    result and the source slot: an inline-op temporary drop or the `w` scope
    exit, then the parameter or `v` scope exit.
  - **Entry.** `ownership-codegen.md` §13.7 half 2 reads `Some(false)` as "an
    in-frame recur transfer". Typecheck also publishes `Some(false)` for a
    result consumed inside the frame, and that fact is true there. Dropping
    the increment is sound only where the source slot's release is suppressed:
    the self-tail flush (the amendment's consuming fact) or the return-COW
    source. The owners are `design`(backend) for §13.7, then `dev`(backend).
    Narrowing the typecheck fact instead would change a cross-crate contract,
    which goes to `arch` and the user.
  - **Coverage miss.** The §13.5 COW-core row enumerates escape × polarity but
    not what consumes the result. Every armed cell with `Some(false)` is a
    recur transfer.
  - **Refuted if** a corrected retention decision leaves any of the three
    shapes RED.
  - **Related, unprobed.** Lead L7 has the same signature: no increment, with
    the slot still released.
  - **Recommendation:** fix in S122, after the ACT-1021 amendment, on the same
    producer seam. The user approved it on 2026-09-30.

##### ACT-1024 — correction evidence delta (2026-09-30)

**Status: binding for the approved fix (user, 2026-09-30), as amended by the
[approved R3 delta](#act-1024-with-the-r3-retirement--approved-evidence-delta-2026-09-30).**
The rule is `ownership-codegen.md` §13.7 and its §13.5 COW-cores row; the
exact change is section 3 of `.local/s122-1024-design-result.md`, with item 4 <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
replaced by section 4 of `.local/s122-1024-r3-design-result.md`. It lands after the ACT-1021 amendment <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
and reuses its consuming claim. No public-API, cache-schema or typecheck
contract change is expected.

**Instrument.** As for ACT-1021: an armed `MarginalPair`
(`CRANELISP_RC_DEC_CHECK`, spec §12.3.1), one difference per pair, each half's
exit asserted. The face is silent unarmed, so an unarmed balance is not
evidence.

**Independent conditions (`test`).**

| ID | Condition | Plausible wrong outcome | Control | At V1 | Class |
|---|---|---|---|---|---|
| W1 | Existing cell | The producer still skips the increment at a `Var` site whose escape fact is `Some(false)` | Existing | RED, same face | Acceptance |
| W-P | `(defn f [p] (vec-len (vec-push p 0)))` on a fresh vector balances | As W1; no recursion is needed | A later use of the source, `(add-i64 (vec-len (vec-push p 0)) (vec-len p))` | RED (measured, freed (40, 2)) | Acceptance |
| W-L | `(let [v (vec-push [] 1) w (vec-push v 0)] (vec-len w))` balances | A fix keyed on parameters, or on the inline-temporary consumer, leaves a `let` source released twice at scope exit | A later use of `v` | RED (measured) | Acceptance |
| W-LOOP | The design's `let`-intermediate loop, `(let [w (vec-push v n)] (go (add-i64 n -1) w))` with `Consumed` flow, balances and still reuses in place | The increment lands but the loop copies every step, or the flush release frees the moved box | The same loop with 0 steps; `reuse_hit` of subject minus control equals the step count | RED predicted | Acceptance; the reuse leg measures §13.7's loop consequence |
| W-M | `(defn f [v] (vec-len (match (vec-set v 0 5) [r r])))` on a fresh two-element vector exits 2 with exactly ACT-1026's one block as its marginal until ACT-1026 lands, then balances | See the [approved R3 delta](#act-1024-with-the-r3-retirement--approved-evidence-delta-2026-09-30) | The same `f` matching the parameter itself, `(vec-len (match v [r r]))`, exits 2 | Balanced by cancellation (measured; [V1 record](#act-1024--v1-record-and-the-w-m-ruling-2026-09-30)) | Safety fence for the match seam |

- **Fixture properties** (`CRANELISP_OWNERSHIP_TRACE`, recorded by `test`):
  W-LOOP's `v` has `Consumed` flow; W-M's scrutinee site is in place and
  absent from `escapes@`.
- **Tags.** Every cell carries
  `class=uaf found=S122 owner=/dev`, with the locus token
  `cow_retains_reused_gate` in `crates/cranelisp-backend/src/compiler/vec_codegen.rs`.
  The fix deleted that function; the token stays as the historical seam.
  W1's "(unattributed)" locus is retokened to it. The gate retires with the
  fix, so the historical-seam prose and `fixed=` follow at V2.
- **File and names** are `test`'s. The face is not tail-specific, so W1 may stay
  where it is while the new cells go in a file named for the behaviour.

**Module evidence (`dev`(backend)).** Design §3 item 6, with its R3 bullet
replaced by the [approved R3 delta](#act-1024-with-the-r3-retirement--approved-evidence-delta-2026-09-30)'s
units, is the contract. The
producer cell and the L8 site-key cell are written first and observed RED;
that discharges detection, and no plant is required. The claimed-site cells
and the amendment's consuming-COW unit row are the negative leg; they must be
unchanged, because §3 item 3 re-routes the amendment's claim through the same
channel.

- **L8 is evidenced at unit only.** Before the fix, its e2e shape also faults
  through the W1 channel, so an e2e pair cannot discriminate the site key.
  *Withdrawn: L8 was refuted as unreachable
  ([adequacy](#backend-corrections--bounded-adequacy-2026-09-30)).*

**Emission comparison.**

- **Goldens (maintenance check).** Checkpoint A is the corpus after the
  amendment's scoped re-baseline at V1. `test` records the source digest and
  the sha256 of every L-B1 and W0.b baseline file there. At V2 both lanes are
  byte-identical to checkpoint A. Any diff stops: nothing is re-baselined
  until QA attributes the frame.
- **Seam dump (diagnostic observer).** `CRANELISP_CODEGEN_DUMP=main::f` for W-P at
  V1 and V2, once with analysis on and once with `CRANELISP_NO_OWNERSHIP=1`.
  - Expected analysis-on diff: one added increment of the result in the
    mutate block and one in the grow block (design §5).
  - Expected toggle-off diff: none.
  - Any other diff is intake for QA; it does not by itself block.

**Visits.**

1. **V1 — `test`, after `dev` lands the ACT-1021 amendment with its alias
   correction.** Part 1 is the amendment's after-fix run, including A-T and
   A-V, and the scoped golden re-baseline, which fixes checkpoint A. Part 2 commits the cells above, retokens W1 and records each
   cell's state, the fixture properties and the V1 dumps on the same binary.
   - W1, W-P or W-L GREEN: stop. The amendment changed the face, and QA
     re-attributes before `dev` starts.
   - W-LOOP or W-M GREEN: a prediction miss, not a stop. QA records the cell
     as a safety fence, whose detection then rests on the `dev` unit cells.
2. **`dev`(backend)** implements design §3, then the release gate.
3. **V2 — `test`, after the fix:**
   - the cells above and their controls;
   - the tail file, all cells, including C-IR's reuse leg, and A-T and A-V;
   - design §4's family row: MS-P8 (`reuse_hit=3`, 0691, 0695), `l_c3_*`,
     F1, 0810, the S121 binder-slot cells, `binding_indirection_consume` and
     `vec_assoc_param_mutate_return_uaf`;
   - `marginal_harness_capability`, `ownership_fences`, both golden lanes
     against checkpoint A, the V2 dumps and `public_api_relocations`.

**Pass.** Every cell above is GREEN, with W-LOOP's reuse difference equal to
its step count. Their controls, the ACT-1021 cells at their amendment values
and the families stay GREEN. The goldens are byte-identical to checkpoint A,
the public API reads +0/−0 and the `dev` release gate is clean. Then comes one
`review`(backend) of both the amendment and this change, in a fresh subagent,
followed by QA's bounded adequacy for ACT-1021 and ACT-1024 and `sprint`'s
§16.5 replay.

**Not allocated.**

- **The middle measured shape**
  `(let [v (vec-push [] 1)] (vec-len (vec-push v 0)))`. W-P and W-L between
  them cover its source kind and its consumer.
- **The moded-argument consumers and L7's two shapes.** After the fix, the
  producer's emission is invariant over the escape fact (unit), which was the
  only input that depended on the consumer. The claim's issuers and
  conditions are unit-pinned (§13.5), and W-LOOP measures the flush release
  these shapes share. Their closure is asserted with a named falsifier: any of
  them RED armed after the fix. They stay §13.3 leads, and a reproduction is
  new memory-unsafe intake.
- **A `--link` or REPL leg.** The producer is shared codegen, and this change
  introduces no mode path.
- **A HEAD run of the new cells.** Their entry revision does not bear on the
  correction. W-LOOP's entry is unmeasured; W-M's subject and both of its
  controls read the same at HEAD (V1 record).
- **L9.** It is a leak lead, outside ACT-1024 (§13.3).

##### ACT-1024 — V1 record and the W-M ruling (2026-09-30)

**Status: resolved by the R3 ruling and the
[approved R3 delta](#act-1024-with-the-r3-retirement--approved-evidence-delta-2026-09-30);
this section is the measured record it rests on.** V1 passed apart from W-M,
and W-M's contradiction exposes two existing defects at the R3 match seam. As designed,
the ACT-1024 fix would turn one of them from a leak into a use-after-free
across a wider set of shapes. `design`(backend) must rule on the R3 seam
before `dev`(backend) starts. The record is `.local/s122-backend-v1-test-result.md` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
(logs under `.local/s122-backend-v1-test/`), and QA's probes are in <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-1024-v1-qa/`: `probe.py`, the `probe-run*.txt` summaries, the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
per-probe logs, and `dumps/` holding CLIF for `main::f`.

**Part 1 — ACT-1021 amendment after-fix run: passed.**
- **Provenance.** HEAD `e4062202`, source digest `872b59a9…`, binary
  `a423324d…`.
- **Result.** 116 run, 114 passed (`part1-prebaseline.log`, `0f40334f…`).
- **The only REDs are the expected two:** W1, with the same face, and
  `clif_golden_lane_no_drift`.
- **GREEN:** C-C2, C-C1c, C-C2′, C-IR's reuse leg, the tail file, A-T, A-V,
  the listed families, `golden_clif_w0b` and `public_api_relocations`
  (+0/−0).
- **Golden drift.** Only the six admissible frames drifted. Their
  classification is identical to QA's final intake, and two captures were
  byte-identical. The six were re-baselined, and the lanes plus
  `ownership_fences` read 44/44 (`part1-postbaseline.log`, `70a24ece…`).
- **Checkpoint A** is `.local/s122-backend-v1-test/checkpoint-A.sha256` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  (`1e461dac…`). It holds all 14 L-B1 and 5 W0.b files on source
  `872b59a9…`.
- **ACT-1023's deletion condition is met:** C-C2′ is GREEN on this tree. QA
  deletes the filing in the change-set that commits the ACT-1021 amendment;
  `sprint` removes the `SPRINT.md` link to it at that commit.

**Part 2 — ACT-1024 cells** (`part2-v1.log`, `11d698e6…`):
- W1, W-P and W-L are RED with the measured face, and W-LOOP is RED as
  predicted. No stop fired.
- **Dump filter.** It is `main::f`: the grammar is `<module>::<symbol>`, and
  a bare `f` matches nothing. The V1 dumps are recorded in `dumps-v1.txt`.

**W-M ruling.** W-M read RED with a marginal of −1. The subject balanced and
the committed control leaked one block, so the RED measured the control and
not ACT-1024. QA's probes (armed, `--no-cache`, on both `a423324d…` and the
HEAD export `733c7335…`) show that the subject balances only by cancellation:
- **Subject.** The producer omits ACT-1024's increment. The var arm forwards
  the scrutinee (`OwnedForwarded`), and `vec-len` does not release a `match`
  that yields its binder. One missing increment offsets one missing release.
  - A shared source takes the copy branch instead, and then the same shape
    leaks one block.
  - Toggle-off leaks one block.
- **Committed control.** Its copy is forwarded by the same seam and is never
  released (the D1 leak below).
- **Correction.**
  - `test` replaces the control with a parameter scrutinee,
    `(vec-len (match v [r r]))`. It is balanced at both revisions and in both
    toggles, so it contributes no leak of its own.
  - Both halves start from a two-element vector and exit 2, so a
    rejected-program exit cannot pass.
  - W-M then reads GREEN before the fix. That is a prediction miss by
    cancellation, and QA does not accept it as correctness evidence.
- **Detection.**
  - After the fix, W-M detects both wrong outcomes its row names.
  - Before the fix it detects nothing. The producer face is covered by W1,
    W-P, W-L and W-LOOP, and the R3 plan by `dev`'s R3 unit cell (design
    §3 item 6), which is written failing first.

**D1 — a join that forwards its own binder, consumed in the frame, leaks**
(ACT-1026 (closed)).
- **Class and scope.** `rc-miscount`, one block per evaluation. It is
  analysis-independent and not memory-unsafe. It needs neither COW nor
  `match`.
- **Shapes.** Each leaks at HEAD and now, in both toggles:
  - `(vec-len (match [1 2] [r r]))`;
  - `(vec-len (let [r [1 2]] r))`;
  - the same with `(vec-push [] 1)` as the value.
- **Controls, each balanced.** Each differs in one respect:
  - the join is returned from `f` and consumed by the caller;
  - the join is bound by `let`;
  - the arm consumes `r`.
- **Seam, in CLIF.** The join transfers its binder out through `skip_var`
  or `OwnedForwarded`. The consumer's temporary-release gate reads the join
  as `NotOwnedHere`, because `value_provenance` classifies an arm or body
  that is a `Var` that way. So neither side releases it.
- **Attribution: provisional.** Which side should change is a design
  question.

**D2 — a forwarding var arm over a retaining COW scrutinee frees a copy
before its consumer**
(ACT-1027, deleted 2026-09-30 after [adequacy](#backend-corrections--bounded-adequacy-2026-09-30)).
- **Class and severity.** `uaf`, memory-unsafe, existing at HEAD.
- **Mechanism.** When the site's retain verdict is true, the R3 plan is
  `OwnedConsumed`, and the arm releases the scrutinee at its end. The retain
  exists only on the mutate and grow branches. On the copy branch, or on the
  compile-time copy path, the released reference is the only one, and the
  arm forwards that value.
- **Measured at escaping sites, today:**
  - the runtime copy branch aborts with `unknown IO tag`: `f` is
    `(match (vec-set v 0 5) [r r])`, and the caller keeps `v`;
  - the compile-time copy path stops with `STALE RC DEC`: `v` is used after
    the match.
  - Both reproduce at both revisions and are clean toggle-off.
- **Controls, each balanced:** the unique-source twin (the mutate branch);
  the last-use twin (the in-place path); and the same call without a
  `match`.
- **Seam, in CLIF (`b1`).** The copy block's result reaches the arm release.
  Then `protect_return_value` increments the freed box, and `f` returns it.

**Why ACT-1024 is blocked.** Design §3 item 4 records `true` for every
`Borrowed` site and makes "is `Borrowed`" the R3 fallback. §13.7 calls
`OwnedConsumed` "the plan the escaping case always took", but D2 shows that
plan is unsound on the copy branch. Implemented as designed, the fix gives D2's
face to every unclaimed `Var`-sourced COW scrutinee forwarded by a var arm,
whatever its escape fact. That includes W-M's committed control (the
compile-time copy path) and W-M with a shared source (the runtime copy branch).
- **Prediction, from source plus D2's measured analogues:** both shapes, which
  leak today, become use-after-free.
- **Falsifier:** either shape balancing, with no stale release, on the fixed
  binary.
- **In-frame `vec-len` hides it.** The consumer's read after the free is not
  instrumented, and no later release follows. So an armed pair on those
  shapes would read balanced.
- **Consequence.** The discriminating layers are:
  - the unit tier, on the arm's release relative to the copy path;
  - an escaping twin, as in D2's cells.

**Ruling required from `design`(backend), before `dev`.** §13.7's R3
consequence must state how a forwarding var arm over a retaining COW scrutinee
balances on the copy branch and path as well as on the mutate branch. It must
also say whether D1 closes with it (D1 and D2 are the two sides of one
disagreement: who owns a binder a join forwards) or stays separate. QA
allocates the post-ruling conditions against that text.

**`test` visit V1b (RED preservation; source-free; may precede the ruling).**
Each cell is an armed `MarginalPair` asserting both exits:

| ID | Subject | Control | Before a fix | Tag |
|---|---|---|---|---|
| D1-M | `(defn f [] (vec-len (match [1 2] [r r])))`, exits 2 | `f` returns the `match`; `main` applies `vec-len` | RED, marginal 1 | `class=rc-miscount locus=crates/cranelisp-backend/src/compiler/fn_compiler.rs::value_provenance_with_calls` | <!-- doc-check: literal reason="Quoted defect-line locus token; a locus records where the defect lived" -->
| D1-L | `(defn f [] (vec-len (let [r [1 2]] r)))`, exits 2 | `f` returns the `let` | RED, marginal 1 | as D1-M |
| D2-C | `(defn f [v] (let [w (match (vec-set v 0 5) [r r]) n (vec-len v)] w))`, `main` applies `vec-len` to `(f (vec-push [] 1))`, exits 1 | the same without `n` (the in-place path) | RED, `STALE RC DEC` | `class=uaf locus=crates/cranelisp-backend/src/compiler/match_codegen.rs::scrutinee_lifetime_for_arm` | <!-- doc-check: literal reason="Quoted defect-line locus token; a locus records where the defect lived" -->
| D2-R | `(defn f [v] (match (vec-set v 0 5) [r r]))`, and `main` keeps `v` and adds both lengths, exits 2 | `main` passes a fresh vector and exits 1 (the mutate branch) | RED, abort | as D2-C |

- **Tags.** Every cell adds `found=S122 owner=/dev`.
- **Loci.** They name where the mechanism was observed. They are provisional
  until the ruling places each fix.
- **W-M.** V1b also corrects its control.
- **Stops:**
  - any subject not RED as stated;
  - any control not balanced.

**Records.** V1b committed the four cells: each subject RED as stated and
each control balanced (`.local/s122-backend-v1b-test-result.md`). The <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
dispositions are in the approved R3 delta below.

##### ACT-1024 with the R3 retirement — approved evidence delta (2026-09-30)

**Status: binding (user, 2026-09-30).**

- **Scope.** ACT-1024's correction plus option A, the retirement of the match
  seam's COW exception (section 4 of `.local/s122-1024-r3-design-result.md`; rule <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `ownership-codegen.md` §13.7). They land in one change-set.
- **ACT-1027** is fixed by that change-set. It closes only on the conditions
  below.
- **ACT-1026** carries to S123, and S122 implements none of it. The ruling
  confirms D1's side: the provenance walk, not the join.
- **Unchanged.** The [correction delta](#act-1024--correction-evidence-delta-2026-09-30)
  binds except where this section amends it.
- **No count ratchet.** No threshold is added, and no safety check is skipped
  or disarmed. W-M's exact residual is the one pinned count; it is
  cell-local, attributed and self-retiring.

**Amended and added conditions (`test`, visit V1c, before `dev`,
source-free).** Every cell is an armed `MarginalPair` asserting both exits.

| ID | Change | Wrong outcome it discriminates | Before `dev` | After the fix | Class |
|---|---|---|---|---|---|
| D2-C | The control becomes the subject without its `match`: `(defn f [v] (let [w (vec-set v 0 5) n (vec-len v)] w))`, same `main`, exits 1 (probe `d2c_ctl`, which leaks 1 at both revisions and in both toggles). `assert_balanced` stays | The old control (the in-place path) differs in two respects. It balances, while the `let`-bound set without a `match` leaks one block (ACT-1028 (closed)). Against it, a correctly fixed subject would read +1, so the cell could not separate a repaired match seam from a leaking one | RED, `STALE RC DEC` | GREEN: marginal 0, no fault | Acceptance (ACT-1027) |
| W-M | `assert_balanced` becomes `assert_residual(1)`, the one block of ACT-1026. Programs, control and name are unchanged | **Marginal 0:** the missing increment again cancels ACT-1026's missing release, so the one-reference result is not delivered at a match-scrutinee site, or the D1 reading is wrong. **A fault:** a release remains on the forwarded value | RED, marginal 0 (the cancellation) | GREEN: exactly 1, both halves exit 2, no fault | Safety fence (match seam) |
| L-CC | **Withdrawn at V1c** ([record](#act-1024--v1c-record-and-the-l-cc-disposition-2026-09-30)). Its control leaks the same block, so the pair reads 0 | — | Not committed | — | — |

- **Why W-M pins a count.** A balance assertion would read GREEN on the
  cancellation, and RED on the correct post-fix state. The exact residual
  gives W-M red-first detection before the fix. It gives no leak slack.
- **W-M's retirement.** ACT-1026's correction restores `assert_balanced` in
  its own change-set. Its residual of 0 forces that change. D1-M and D1-L
  remain the leak's independent, unignored REDs.
- **Mechanical.**
  - `join_forwards_its_binder.rs`'s module doc drops "provisional until the
    ruling". The ruling confirms both loci as the seams where the defects
    lived.
  - W-M's comment states the exact residual and its retirement, replacing
    "not evidence until that fix lands".
- **V1c** is done; the [V1c record](#act-1024--v1c-record-and-the-l-cc-disposition-2026-09-30)
  holds its states.

**Module evidence (`dev`(backend), RED-first, one change-set).** R3 §4 item 4
replaces design §3 item 6's R3 bullet. Design §3 item 6's other cells stand.

| Cell | Before the fix | After | Role |
|---|---|---|---|
| Producer (design §3 item 6) | RED | GREEN | Detection |
| L8 site key (design §3 item 6) | RED | GREEN | Negative leg: the shape is unreachable, and the key is structural ([adequacy](#backend-corrections--bounded-adequacy-2026-09-30)) |
| U-R3a, runtime copy: `(defn f [v] (match (vec-set v 0 5) [r r]))`, `v` owned, escaping site fact. The scrutinee value gets no release inside the arm, and `f`'s return adds no increment of the match result | RED | GREEN | Detection (ACT-1027) |
| U-R3b, compile-time copy: `(defn f [v] (let [w (match (vec-set v 0 5) [r r]) n (vec-len v)] w))`. The `vec-set-copy` result gets no release before `w` binds | RED | GREEN | Detection (ACT-1027) |
| U-R3c: a consuming arm `[r (vec-len r)]`, and a constructor or wildcard arm, over the same scrutinee release it once at the arm's end. U-R3a's and U-R3b's shapes are byte-identical toggle-off | GREEN | GREEN | Negative leg |
| Escape-axis invariance through the match: U-R3a's plan and emission match for `Some(false)` and `Some(true)`, with the retention on mutate and grow | — | GREEN | Invariance |
| Plan table: a forwarding arm over any owned temporary is `OwnedForwarded` | — | GREEN | Pure |
| Claimed sites unchanged (design §3 item 6) | GREEN | GREEN | Negative leg |

- **Retired cells.**
  - `the_cow_retain_exception_forces_a_release_on_a_forwarding_arm`;
  - the reconciliation units in `fn_compiler.rs`;
  - the `cow_site_retain_verdict` cases in `vec_codegen/cow_gate_tests.rs`.
- **Detection** rests on the four cells observed RED first. No plant is
  needed.
- **No detective control.** The retirement deletes the retain query, the
  recorded decisions and the reconciliation, so a second COW reader cannot be
  written (structural). No census or runtime check is added.

**After-fix conditions (added to V2).**

- **D2-C and D2-R are GREEN,** with their controls as they are after V1c.
- **W-M is GREEN** at residual 1, and both halves exit 2.
- **W-M's attribution control** (diagnostic observer, one run, not
  committed): the consuming-arm twin
  `(defn f [v] (match (vec-set v 0 5) [r (vec-len r)]))` on the same
  two-element `main` exits 2, and it balances against W-M's control.
  - If it is unbalanced, stop: W-M's residual is not the forwarding join's,
    and QA re-attributes.
- **D1-M and D1-L are RED at marginal 1, unchanged.** Any other value
  stops, because the change was not meant to reach them.
- **ACT-1028's shapes** (diagnostic observer, one run, not committed): see the
  [V1c record](#act-1024--v1c-record-and-the-l-cc-disposition-2026-09-30).
- **The correction delta's V2 list, pass condition and review sequence
  stand.** That includes the goldens being byte-identical to checkpoint A
  (the R3 ruling predicts no diff) and a public API of +0/−0.
- **Other REDs.** A family cell that turns RED at V2 is a stop.
  - If QA attributes it to ACT-1026, it stays RED and unignored. Its face must
    be exactly +1, with no fault, on a forwarding join over a `Var`-sourced
    COW, and a returned or consuming control must balance.
  - It then joins ACT-1026's carried faces and K4's expected set.
  - No residual pin is added.

**Not allocated.**

- **A committed cell for each newly exposed face.** These are the `let`
  forwarder `(vec-len (let [r (vec-push v 0)] r))`, a shared-source W-M, and
  0668 cell B, which asserts only its value. D1-M and D1-L already carry the
  mechanism. The faces go to ACT-1026 as S123 census input.
- **A seam dump for the match change.** U-R3a pins the removed release and
  the removed increment.
- **A `--link` or REPL leg,** as in the correction delta.
- **The D2-R harness label** (V1b observation). `helpers/marginal.rs` reports
  a child's abort as a harness or child-startup failure. The real face is
  recorded in its stderr, and after the fix D2-R is expected GREEN. So the
  label changes no verdict here. `test` may teach the harness to report a
  child killed by a signal as a verdict at its next touch of `marginal.rs`,
  with its capability fence re-proven.

**Closure.**

- **ACT-1024:** as the correction delta states.
- **ACT-1027:**
  - D2-C and D2-R are GREEN at V2;
  - U-R3a and U-R3b were observed RED before the fix and GREEN after;
  - review finds no blocking issue;
  - QA's bounded adequacy judgment finds these conditions met.
  QA then deletes the filing. `test` adds `fixed=` and switches the prose to
  the past tense.
- **ACT-1026:** stays open to S123 (see its filing).

##### ACT-1024 — V1c record and the L-CC disposition (2026-09-30)

**Status: V1c done; `dev`(backend) READY.** Source:
`.local/s122-backend-v1c-test-result.md`. HEAD `e4062202`; source digest <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`872b59a9…`; binary `a423324d…`, the binary V1b used. Log
`v1c-final.log` `975fa595…`; halves `halves.txt` `457cda79…`.

| ID | State before `dev` | Delta expectation |
|---|---|---|
| D2-C | RED: subject `STALE RC DEC`; control exits 1, no fault | Met |
| D2-R | RED: `unknown IO tag` abort | Met |
| W-M | RED at marginal 0, the cancellation; both halves exit 2 | Met |
| D1-M, D1-L | RED at marginal 1 | Met |
| L-CC | Read marginal 0; its control leaked 1 | Stop; withdrawn |

**L-CC disposition.**

- **Withdrawn, not re-paired.** Its subject (`d2c_ctl`) and control, the
  in-place twin `(defn f [v] (let [w (vec-set v 0 5)] w))`, each leak one
  block (allocs/deallocs 3/2 and 2/1, same `main`). A cell committed on that
  pair would be a GREEN defect record over a false comparator.
- **The locus premise fails.** The leak is not specific to the compile-time
  copy path, so `compile_vec_set` is not its locus.
- **Attribution is unknown.** The R3 ruling does not claim the leak for
  ACT-1026. It is intake
  ACT-1028 (closed),
  carried to S123 under the approved carry.
- **Not material to the approved fix.** L-CC governed no ACT-1024 or ACT-1027
  condition. It existed only to keep the leak visible, and ACT-1028 now does
  that. The red-first states `dev` needs are met.

**D2-C's limit.** Its halves differ only in the `match`, so D2-C measures
whether the arm forwards transparently. Its control leaks ACT-1028's block.
A GREEN D2-C does not show that the forwarded copy is leak-free; that
remains ACT-1028's.

**V2 additions.**

- **D2-C at marginal −1 stops.** The fix repaired the leak only in the
  `match` form, and QA re-attributes.
- **ACT-1028's shapes** (diagnostic observer, one run, not committed):
  `test` re-runs `.local/s122-backend-v1c-test/halves.py` on the fixed <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  binary and records each half's counts.
  - A fault in either `let`-bound half stops V2, because it would be a new
    release on those shapes.
  - A count change does not block ACT-1024 or ACT-1027. It is recorded on
    ACT-1028 for S123.

**Next touch of `join_forwards_its_binder.rs` (`test`).** D2-C's comment
names ACT-1028 as the owner of the control's leak. This does not block `dev`.

##### ACT-1021 amendment — final intake (2026-09-30)

These are the consequences of the amendment's `dev` visit
(sections 4–5 of `.local/s122-tail-cow-dev-result.md`) and of the alias design <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
(`.local/s122-tail-alias-design-result.md`). The ACT-1021 no-regression <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
condition and the ACT-1024 scope are unchanged. The QA report is
`.local/s122-tail-final-intake-qa-result.md`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Golden drift: all conforming (maintenance check).** QA mirrored
`clif_golden.sh`'s capture without its 40-line truncation
(`.local/s122-tail-final-intake-qa/golden_fulldiff.py`), on the `dev` binary <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`225bce8e…` from source `ab8004af…`.

- **Scope.** 10 of 14 L-B1 entries are byte-identical. Each drifted entry
  changes one frame, and frame counts are unchanged.
- **Six frames changed,** each with the same normalized delta
  (`classify_frames.py`):
  - the `u0:14 (i64, i64)` import and the copy-block release are added;
  - the unique-block `atomic_rmw add` and the slot's single-argument flush
    release are removed.
- **This is the amendment's designed emission.** The admissible frame set now
  lists all six frames.
- **The f4 frames `peers-helper` and `mask-to-digits-helper` did not change.**
  Their push is an out-of-line copy call, not an in-place site. `dev`'s
  source-based list overstated the drift.

**Alias correction: it belongs to ACT-1021.** The mechanism is
`heap::compute_last_uses`, which omits a variable-pattern match binder
(design result §1).

- **The HEAD use-after-free folds into ACT-1021.** `dev` measured it at
  `e4062202`. It has no filing of its own and is disclosed at the Phase 5 → 6a
  presentation. The mechanism class is `enumeration-miss`, and the face is
  `uaf`.
- **Unit (`dev`(backend)).** Design result §2.4 is the contract: the map cell
  and the existing backend cell are observed RED first, then GREEN, with the
  negative legs listed there. The backend release gate must be clean.
- **Independent (`test`):**

| ID | Condition | Plausible wrong outcome | Control | Class |
|---|---|---|---|---|
| A-T | `.local/s122-tail-cow-dev/probes/alias_into.cl` as an armed `MarginalPair`, `// defect: class=enumeration-miss locus=crates/cranelisp-backend/src/heap.rs::compute_last_uses found=S122 owner=/dev`. It balances and exits **3** | The push takes the in-place core although `alias` still views the box | The same program forwarding `q` instead of `alias`: a direct later use, so the push copies | Acceptance | <!-- doc-check: literal reason="Quoted defect-line locus token; a locus records where the defect lived" -->
| A-V | `(let [v (vec-push [] 9)] (match v [a (let [w (vec-push v 1)] (vec-len a))]))` yields **1** in every mode | The in-place write is visible through `a` (predicted 2) | — | Acceptance for the non-tail value face |

- **Expected values.** Design §3 swaps the probes' values. `alias_into.cl`
  computes 3 and `alias_consumed.cl` computes 8.
- **`alias_consumed.cl` is not allocated.** Its base case pushes a
  frame-owned parameter at its last use, which is W-P's ACT-1024 face. So it
  cannot discriminate the alias edge before V2.
- **Not allocated:** L10.

**Sequence.**

1. **T0, `test`, on the current tree.** Commit A-T and A-V, and record them
   before the fix.
   - A-T must be RED for its intended reason, a stale release on `q`'s box,
     and its control GREEN. If A-T is GREEN, stop: QA re-attributes.
   - If A-V reads 1, that is a prediction miss, not a stop. A-V becomes a
     safety fence.
2. **`dev`(backend):** the alias correction.
3. **V1, then ACT-1024, then V2,** as in the ACT-1024 delta. If the alias
   correction changes any golden frame, stop at V1 as intake.
4. **One `review`(backend)** of the amendment, the alias correction and
   ACT-1024.

**Clean-cache evidence (`arch`'s request).**

- **Already clean by construction:**
  - every armed cell and both golden lanes run `--no-cache`;
  - the unit tier has no module cache;
  - other e2e cells use per-test temporary directories.
- **The exposure is in-place runs** against git-ignored `.cranelisp-cache/` <!-- doc-check: literal reason="Runtime working path named on purpose" -->
  directories. Their restored objects carry the base `BUILD_ID`.
  - During `dev`'s full run at 12:54, caches were written under
    `tests/fixtures/web_fanout/`, `examples/`, `examples/25-modules/`,
    `examples/26-method-import/` and `exemplar/`'s sub-libraries.
  - `concurrency_fanout_web.rs` runs `--run tests/fixtures/web_fanout/main.cl`
    from the repository root. `launch_grid_corrupt.rs` runs in its fixture
    directory, and that fixture's cache was last written on 2026-09-25.
  - `fixture_tree` copies such a directory.
- **Condition.** V1, V2, K4 and `sprint`'s §16.5 replay each start by
  removing those ignored caches, and record the listing before and after.
- **Intake (maintenance, `test`).** Tests that write under checked-in paths
  break `tests/AGENTS.md`'s fresh-directory rule. The in-place writers are:
  - `concurrency_fanout_web.rs`;
  - `launch_vec_send_corrupt.rs`, which runs `--run` without `--no-cache` in
    `tests/fixtures/web_launch_vec_send_corrupt/`. Its git-ignored cache was
    written at 12:54 on 2026-09-30, and V1 found it after purging the six
    listed directories;
  - the unidentified writers of the `examples/` and `exemplar/` caches.

  Every later purge also removes that fixture's cache. None blocks compiler
  acceptance. The repair carries to S123 as
  [ACT-1032](../../sprints/actions/ACT-1032-test-cache-directory-isolation.md).

**`mode_gating_guard::mode_gating_origins_are_allowlisted`: maintenance
drift, not behaviour.**

- **Source.** The flagged origin, `None if self.shared.run_mode.is_repl() =>`
  in `register_entry_module`, is K1's approved ACT-1004 fix
  ([int §6.1.1](../../design/int/int.md#611-a-missing-entry-source-file)).
  CLI §0.5.5 rule 2 prescribes different behaviour per mode, and the branch
  is the single late decision on the resolver's answer.
- **Acid test.** It passes: no two paths do the same work.
- **Why the K1 gate missed it.** K1's `dev` gate ran `--lib` only and
  deferred the full run to K4, where the guard fired. No defect escaped.
- **Owner.** `test` adds the allowlist entry with that one-line rationale,
  landing with K1.

**Worker RED, once: intake.** See
ACT-1025 (resolved S123).

### Acceptance verification T1–T4 (2026-09-27)

The user authorised T1–T4 on 2026-09-27 and did not select T5. `test` ran it as
sole Cargo owner (`.local/s122-acceptance-t1-t4-test-result.md`, logs <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
alongside). QA added seam probes on the same-source debug binary `ce266062…`
(`.local/s122-acceptance-t1-t4-qa/`). Those probes are diagnostic observers, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
not committed evidence. Each subject failed in `focused-1.log` for its intended
reason, and each control passed. This establishes the pre-fix RED for every
subject.

| Cell | Class | Governs |
|---|---|---|
| T1 lane, modules, self-check | Maintenance check | The eval instrument (G-1) |
| `repl_persist::persist_macro_replacement_persists_through_restart` (RED), `…persist_function_replacement_persists_through_restart` | Acceptance | REPL §18.8 |
| `spec_05_definitions::impl_method_named_like_field_accessor_registers_beside_accessor` (RED), `…impl_method_with_distinct_name_registers_beside_accessor` | Acceptance | Spec §7.3.1 |
| `spec_07_traits::trait_qualified_method_call_dispatches` (RED), `…trait_method_bare_call_and_qualified_value_dispatch` | Acceptance | Spec §7.4.2a |
| `repl_persist::persist_cache_restored_declarations_survive_repl_edit_regen` (RED) | Acceptance | REPL §15.4 rule 1 |
| `repl_persist::persist_bug0220_cache_restored_userfns_survive_repl_edit_regen` (control) | Safety fence | The 0220 function loss |

The retired `spec_05_definitions` collision `_rejected_neg` cell was stricter
than its authority. It enforced the rule superseded on 2026-09-02, so
it is removed, not relabelled.

#### T1 — eval instrument currency

G-1 is satisfied. The launcher needed interactive approval, so `test` ran its
exact `cargo nextest` command with `--target-dir target/agent`. It passed the
test-process `CARGO_TARGET_DIR` through Cargo `--config env.…`.

- **Equivalent to the launcher.** The launcher, unchanged since `710bc454`,
  only sets that variable and runs the same command.
- **Right binary.** `agent_flag_accepted_on_agent_build` passed. It fails on the
  non-agent default binary, so the lane spawned the agent binary `2529b8b6…`.
  The self-check report records the same hash, the HEAD and the dirty diff.
- **Module selection.** `--lib` selected 137 of 137. The different skipped
  count reflects the selection universe, not coverage.
- **Limit.** The literal script did not run at this checkpoint. A re-run would
  add no discrimination, so none is requested.

#### T2 — macro replacement persistence

- **Symptom.** The backing file keeps the first body, and restart reverts the
  admitted replacement.
- **Control.** A function replacement passes every leg.
- **Seam observation.** After each replacement, QA read `/source k` and
  `/sexp k`. The function record shows the new form in both. The macro record
  shows new `source` but stale `sexp`. Each saved file matches its `sexp`.
- **Writer.** `src/process_form/form_dispatch.rs::record_macro_introspection`
  sets `sexp` only when it is absent. The defn writer in `process_form.rs`
  overwrites it.
- **Why the stale form wins.** Save emits verbatim `source` only when it
  re-parses to the recorded `sexp`, so the stale `sexp` render wins.
- **Attribution.** Class `partial-record-update` (added to the vocabulary this
  visit), at that locus.
- **Falsifier.** If a writer that replaces `sexp` on a successful replacement
  leaves the file leg RED, the attribution is wrong.
- **Where it entered.** Coverage: §18.8 macro replacement had no allocated
  condition.
- **Fix evidence.** The subject flips GREEN. `dev` adds a unit test at the
  writer. The `expanded` carrier has the same absent-only guard, so the unit
  test covers every carrier the fix touches.

#### T3 — accessor-named impl method

- **Change to the allocated control.** The allocated control read
  `(HasW.w (Box 5))`, and it failed on the non-colliding impl. Under the stop
  rule, the failure was reattributed rather than tagged.
- **Redesigned cells.** They read each method through its canonical value,
  `(let [f HasV.v] (f (Box 5)))`, and the accessor through `Box.v`.
- **What the cells discriminate:**
  - rejection loses the confirmation line and the 99;
  - displacement of the accessor loses the 5.
- **Independence.** The collision diagnostic is raised at impl time, before any
  call, so the subject does not depend on the §7.4.2a defect.
- **Attribution.** Class `wrong-reject` is confirmed. The diagnostic is
  `check_impl_method_accessor_collisions`'s message, and the control registers.
- **Where it entered.** Source was not corrected after the 2026-09-02 ruling,
  and a stricter e2e cell hid the gap.
- **Fix-time conditions:**
  - `dev`(typecheck) corrects the four `impl_method_colliding_*` module cases
    in the same change-set.
  - `test` adds one negative cell: a bare `v` compatible with both `Box.v` and
    `HasV.v` is rejected as ambiguous (§7.3.1, §8.6.5). The wrong outcome it
    catches is a silent pick of one declaration. It cannot be authored before
    the fix, because the collision rejection would mask it.

**§7.4.2a — qualified call (G-7).**

- **Symptom.** A call-position `HasW.w` fails codegen on the doubled carrier
  key `HasW.HasW.w$…Box`, in the REPL, a `defn` and `--run`.
  `(Num.+ 1 2)` fails the same way.
- **Controls.** The bare call and the qualified value both dispatch.
- **Class.** `resolver-mirror` is confirmed at the carrier: only the spelling
  or position differs, and the published key carries the written spelling.
- **Locus (provisional).** `crates/cranelisp-typecheck/src/traits/dispatch.rs`.
  `try_resolve_selected_trait_method` strips the qualifier;
  `try_resolve_trait_method` mangles its `callee_name` as given.
- **Unobserved.** Which caller passes the written spelling: `infer.rs` at
  1247, 1294 or 1716, or `mono_collect.rs` at 1227.
- **Falsifier.** If `callee_name` at the mangle is bare `w` for the failing
  call, the attribution is wrong.
- **Where it entered.** Coverage: §7.4.2a had no cell. Nothing shows the call
  ever worked, so no regression is claimed.
- **Fix evidence.** The subject flips GREEN. `dev` adds a unit test that also
  covers the builtin-collapse branch (`resolved_builtin_for_trait_method`),
  which a user-trait-only fix could leave broken.
- **Also noted.** The diagnostic exposes a doubled mangled subject, a further
  instance of 0915's presentation class. No new filing is needed.

#### T4 — declarations after a warm-cache restart

- **Symptom.** A warm-restart regeneration writes only the import and the new
  function. The cold restart then lacks `weigh` and `Box.v`.
- **Control.** The function case passes and differs only in declaration kind.
- **Mechanism (confirmed by the correction).** Save renders traits, types
  and impls only from introspection records. A cache restore leaves those
  records empty, and the pre-fix 0220 rehydrator refilled only plain callables.
  It is now the kind-general
  `src/save.rs::rehydrate_introspection_from_source`.
- **Attribution.** Class `enumeration-miss` is plausible but provisional. The
  locus `src/save.rs::generate_module_source` names the regeneration seam.
- **Falsifier.** If rehydrating those kinds leaves the RED, the attribution is
  wrong.
- **Warm-cache lead: a second face of G-4, not a separate defect.**
  - Control: hand-editing `user.cl` to drop the declarations invalidates the
    cache, and they disappear.
  - After a lossy regeneration, the manifest's `source_hash` equals the new
    file's SHA-256, while `user.meta.json` still carries `Box`, `Weigh` and the
    impl.
  - The cache therefore certifies a file that lacks what it serves. The loss
    stays hidden until the cache is invalidated.
  - The T4 cold leg discriminates the root, so no further cell is allocated.
- **Design constraint.** Route implementation through design(int), per
  ACT-0980. §15.4 rule 6 (cache independence) requires rules 1–4 whether
  definitions were compiled from source or restored from the cache; it
  places no content obligation on the cache metadata.

**Incidental lead, outside this visit.**

- **Observation.** Regeneration wrote `deftrait Weigh` before
  `deftype Box`, which had been entered first.
- **Conflict.** The [persistence design](../../design/int/session-persistence.md#13-section-order)
  orders by kind and alphabetically. [REPL §15.4](../../repl/spec/15-session-persistence.md#154-regeneration-integrity)
  rule 2 requires authorship order, and that rule is untested (`[R4 S52]`).
- **Status.** A candidate spec-versus-design conflict. It is recorded here for
  a user decision on intake, not attributed.

#### Handoffs

- **Coordinator, mechanical.**
  - The defect-comment corrections, and the design citation replacement in the
    QA result `.local/s122-acceptance-t1-t4-qa-result.md`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - Commit them in the same change-set as the cells, so the citation gate
    returns GREEN.
- **User, in risk order.** G-4, G-2, G-7, G-3; then G-5 and G-6.
- **After a fix decision.** Each fix follows METHOD §2.2 with the conditions
  above. Run the full suite once after source changes.

### Persistence correction — evidence delta (2026-09-27)

The user approved fixing G-4 and G-2 together. The governing design is
[session persistence §2.4](../../design/int/session-persistence.md#24-authored-form-records)
and [§12.3](../../design/int/session-persistence.md#123-enumeration): a
kind-general rehydrator over the hash-certified backing file, a refusal instead
of a silent omission, and a replacing macro writer. The repair is int-private.
This delta adds only what the T2 and T4 cells do not already discriminate.

**Existing evidence, unchanged.** The T2 and T4 subjects must flip GREEN. Their
controls must stay GREEN: the function replacement and the 0220 function
restore. Their pre-fix REDs are recorded above.

| ID | Condition and plausible wrong outcome | Layer, owner, class | RED and control criteria |
|---|---|---|---|
| PC-1 | **Fresh-load face of §15.4 rule 1.** Type, trait and impl declarations loaded from a file without a cache survive the next REPL regeneration, and a cold restart still has them. Wrong: the regeneration drops them, because a fresh load writes no declaration record (design's source read, unobserved). A false refusal is also wrong: it leaves the file unchanged, without the new definition. No cell regenerates after a fresh load of declarations | e2e, `test`, `tests/repl_persist.rs` §15.4 section. Acceptance | The T4 cell's structure, with session 1 replaced by a seeded `user.cl`: the T4 import and three declarations plus one `defn keep` returning 7. Session 1 is a fresh temp dir. It checks `(weigh (Box 41))` gives 42, then defines `added`. The regenerated file holds each declaration exactly once, plus `keep` and `added`. Remove the cache, then restart: 42, 5, 7 and 3, and no `Error`. **Pre-fix RED:** write and run the cell before `dev` changes source. The intended reason is that the declarations are missing while `keep` and `added` are present. The in-cell `keep` is the control that differs by kind. If it is GREEN pre-fix, the design claim is falsified: keep the cell with no `// defect:` line and report. For any other failure, stop and report to QA |
| PC-2 | **Rehydration key and scope.** Each native definition form in the certified file is keyed exactly as a live turn keys it, including impls where rows 1 and 3 take the key from settled names. Wrong: a key disagreement or unhandled form gives a false refusal after a warm restart, so later definitions stay unsaved. The T4 shape cannot reach those variants | Module, `dev`, `src/save.rs` | One table-driven cell covering a type, a trait, an own-trait impl, an imported-trait impl known only through `written_trait_impls`, an HKT echo-head impl, a private head and a top-level `begin` member. Each gets the live-turn key, and every impl key equals its rows 1/3 label. It must be RED against the current rehydrator |
| PC-3 | **Absence and liveness.** Wrong: a text-only REPL declaration record is overwritten by the file's older generation. This silently reverts a same-session redefinition, the ACT-0970 face for declarations. Also wrong: a non-live impl form is rehydrated and emitted beside `append_failed_forms` | Module, `dev`, `src/save.rs` | Three negatives or legs: a text-only record is untouched; a CLIF-only record is filled; an impl not in `written_trait_impls` is not rehydrated |
| PC-4 | **No silent omission ([§2.4.3](../../design/int/session-persistence.md#243-no-silent-omission)).** A selected entry with no renderable record causes no write. The file bytes stay unchanged, and a warning names the entry. Wrong: the entry is dropped and the file written, which is the pre-fix behavior | Module, `dev`, `src/save.rs`. Acceptance for §2.4.3. Its only public trigger is the known limit (lead SL-1), so no e2e cell is allocated | RED against the pre-change generator, which writes without the entry, then GREEN. No planted-fault run beyond that |
| PC-5 | **Macro record replacement.** A second publication replaces `sexp` and `source`, and clears an `expanded` that the new generation lacks. Wrong: a stale carrier survives. The T2 cell observes only `sexp` through the file | Module, `dev`, `src/process_form/tests.rs` | RED against the absent-only writer |
| PC-6 | **False-refusal measurement.** Every existing regeneration cell detects a false refusal: an unwritten or unchanged file fails its restart leg | Full suite, `dev`, once after the source change. Measured | Any GREEN that flips is a design finding and returns to design(int). Do not suppress or retag it |

**Not allocated.**

- A warm-restart imported-trait e2e: PC-2 discriminates the key at its seam.
- The unparseable-file cell and a separate dedup negative: PC-6 measures the
  dedup render through existing regeneration cells.
- Separate sum/product type cells.
- A planted-fault run for PC-4.

`dev` may add module cells; QA does not require them.

**Traceability and notation (`test`, after the fix).**

- Stamp both subjects and PC-1, if RED pre-fix, with `fixed=`.
- The T4 and PC-1 class `enumeration-miss` is confirmed: PC-2 and T4 flipped
  together. Their `locus=` token keeps the historical callable-only
  rehydrator's name, per the notation rule. Its current replacement is
  `src/save.rs::rehydrate_introspection_from_source`.
- The band now cites T4, PC-1 and the 0220 control on REPL §15.4 rule 1, and
  T2 with its control on the §18.8 persistence paragraph.

**Leads, unconfirmed.** These come from design's source read and were
recorded in the int design's former §2.4.4 known limits. That list is retired;
its current carriers are
[§2.4.1](../../design/int/session-persistence.md#241-who-writes-a-record) and
[§2.4.5](../../design/int/session-persistence.md#245-editing-a-cache-installed-module).
They are neither attributed defects nor part of this repair. Each needs a user intake
decision.

- **SL-1:** definitions produced by an expansion in a cache-restored module
  are unrendered. After the repair, regeneration refuses instead of dropping
  them.
  - **Reachable through stdlib `def`.** It expands to
    `(begin (defn x-def …) (defmacro x …))`, so `x-def` would have no record
    after a warm restart. By source read, a REPL `(def x 1)`, a warm restart
    and any later definition would make every later regeneration in that
    session refuse.
  - **Before and after.** Today the same path would silently drop `x-def`.
  - **Checkpoint.** Present the refusal together with this face.
- **SL-2:** a stale REPL declaration record after a watcher reload of an
  external edit.
- **SL-3:** the function record is written before publication, so a rejected
  redefinition may persist at the next regeneration. **Highest severity.**
  Falsifier: reject a redefinition, define something else, then cold restart.

**Blockers:** none for this correction.

- **Rule 6.** §15.4 rule 6 (cache independence) is approved wording. Its
  rule 1 face is evidenced on both legs; see [retained residuals](#retained-residuals)
  for the rest.
- **§15.1 step 2.** A §2.4.3 refusal also leaves §15.1 step 2 (regenerate on
  every successful definition) unmet for that turn. It refuses only where
  writing would violate rule 1. This is a disclosure, not a new rule.

**Sequence (Cargo serialized).**

1. `test`: PC-1 and its focused pre-fix run.
2. `dev`(src): PC-2 to PC-5 RED first, then the fix, focused GREEN on T2, T4,
   PC-1 and the controls, then PC-6.
3. `test`: stamps.
4. `review`.
5. QA adequacy.

**PC-6 result.** The full run on the corrected tree had 6222 tests: 6218
passed, 4 failed and 1 was skipped (`.local/s122-persistence-test/visit2/full-suite.log`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- Three failures are recorded defects: G-3, G-7 and DT-1.
- The fourth is this document's stale rehydrator citation, now reconciled.
- No regeneration cell flipped. This measures only the shapes the suite
  already writes. F1 and F2 below are shapes it does not write.

#### Review findings F1–F3 and A1 — classification (2026-09-27)

The source is `.local/s122-persistence-review-result.md`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **Observer.** The coordinator ran QA's basket
  (`.local/s122-persistence-review-qa/basket.sh`) on the frozen pre-fix binary <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `ce266062…` and post-fix binary `e6076b17…`. The log is
  `.local/s122-persistence-review-qa/basket-coordinator.log`, with both <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  hashes verified.
- **One deviation.** The child `HOME` assignment was omitted; nothing else
  changed.
- **Authority.** The basket is a diagnostic observer, not committed evidence.
- **Classification rule.** The table classifies what was observed. The
  review's source predictions supply no fix.

| ID | Observed on both binaries unless stated | Classification | Disposition |
|---|---|---|---|
| F1 | The renamed import is rejected at parse (`expected symbol for import name`) before any impl exists. The unrenamed control persists the impl and `g`, and its cold restart gives 2 | **Not a regression; latent.** No rename reaches the compiler | Not blocking. PC-7 and PC-7m are retired as unconstructable. ACT-0997 (closed) takes the intake, and design §12.3 records the premise |
| F2 | A REPL-turn `begin` is written twice. A file-loaded `begin` is written twice post-fix. Pre-fix, the file-loaded `begin` is lost and its cold restart fails (`undefined variable: show`). Every post-fix cold restart gives 41 and 1 | **Existing defect** against design §1.4's "emitted once". The repair extends it to a path that previously lost the form. §15.4 rule 1 held in every restart | Not blocking. The user chose to fix it; [corrected](#f2-correction--adequacy-2026-09-27) |
| F3 | The watcher refuses the reload (`illegal callable origin/lifecycle pairing`), so the review's mechanism is never reached. The next definition turn then overwrites the external edit: pre-fix without `T`, post-fix with the old `T` | **Mechanism unobserved; not a regression.** The refusal and the overwrite are pre-existing defects outside this repair | [ACT-0998](#act-0998--failed-reload-edit-loss-closed) takes the intake. Design §2.4.4 needs a record correction. No cell here |
| A1 | Both binaries reject `base`'s type change, naming `d1` and `d2` as blocking dependents. Warm and cold, `d1` and `d2` stay 1, and the file is identical | **No divergence** | Closed; no cell |

**F1 — impl identity has two derivations.**

- **The two derivations.**
  - The live turn and the rehydrator key an impl by its written spelling,
    through `src/session_v4/types.rs::definition_result_symbol`. <!-- doc-check: literal reason="Seam as it stood at S122; row D10 (42e6d929) removed the function" -->
  - Rows 1 and 3 label it from settled names, through `src/save.rs::impl_label`. <!-- doc-check: literal reason="Seam as it stood at S122; row D10 (42e6d929) removed the function" -->
    Those names come from `WrittenTraitImpl`'s canonical trait and type.
- **Why they agree today.** Without a rename, the written head name is the
  declared name:
  - `TypeRef` and `TraitRef` keep the qualifier apart from `name`;
  - the language has no type synonyms;
  - the frontend rejects every renamed entry
    (`crates/cranelisp-frontend/src/module_extract.rs`, `expect_symbol`), and
    `ImportNames` cannot represent one.
- **Where they would diverge.** Once §8.3.5 renames parse,
  `(import [lib [(Box B)]])` then `(impl W B …)` gives two keys. Each
  regeneration would then refuse to write the module.
- **Where it entered.** Design §12.3 asserted that the keys agree without
  saying why. PC-2 omitted the rename axis, which cannot currently be
  constructed.
- **Falsifier of "latent".** An impl head whose written name differs from its
  settled name without a rename. Neither the language nor the basket supplied
  one.

**F2 — a shared `begin` is rendered by more than one section.**

- **Mechanism.** The §1.4 authored-form dedup covers only the function and
  macro section. `(begin (deftype Token MkToken) (impl Show Token …))` is
  rendered by the type section and again by the impl section.
- **REPL-turn face.** It predates the repair: both binaries write two copies.
- **File-loaded face.** The repair replaced loss with duplication. The
  rehydrator records the outer `begin` for each member.
- **Severity.** A duplicated `begin` reloads cleanly, so round trip holds.
- **Bounded (source read).** `src/save.rs::rehydrate_introspection_from_source`
  fills only absent records, keyed by definition. A file that already holds
  the duplicate therefore regenerates the same copies without growth. The copy
  count is at most the number of sections the `begin` spans. Falsifier: a
  later regeneration writes a third copy.
- **Where it entered.** A QA allocation miss. PC-6 declined a separate dedup
  negative, and no existing cell writes a `begin` that spans sections.

##### F2 — the one user choice

**Decided 2026-09-27: fix now** ([SPRINT](../../sprints/archive/sprint-122.md), "Mixed-section
begin repair approved"). The carry branch was not taken. The G-2/G-4
correction was adequate without an F2 fix; the choice weighed:

- **Risk.** Round trip held and the copy count was bounded, but the file was
  less faithful to what the user wrote (§15.4, the authorship-intent note after rule 6). An unprobed hazard
  (source read): an external edit of the first copy loses to the older second
  copy, which loads after it.
- **Fix now, as delivered.** §1.4's single authored-form dedup extends to every
  declaration section. The change is int-private and design §1.4 stands:
  - PC-8 is acceptance: RED on the pre-fix build, then GREEN;
  - `dev` extends `rehydrated_module_regenerates_every_definition` with a
    cross-section `begin`.

The outcome is [F2 correction — adequacy](#f2-correction--adequacy-2026-09-27).

**F3 — a rehydrated declaration record goes stale after a watcher reload.**

- **Mechanism, still a source read.** SL-2's mechanism: nothing refreshes a
  declaration record when a reload succeeds. It now reaches records the
  rehydrator fills from the file, not only text-only REPL records.
- **Basket.** Inconclusive, as predicted. `(T.w (T 1 2))` failed because the
  reload itself was refused.
- **What it showed instead.** Two pre-existing defects on both binaries,
  recorded in ACT-0998 and not attributed to this repair:
  - the refusal of a spec-valid product-type edit;
  - the overwrite of the user's edit by the next definition turn.
- **Scope.** A record correction to design §2.4.2 and §2.4.4 limit 2. No cell,
  and no fix scope.

**A1 — redefinition residue over a cache-restored `begin`.**

- **What changed.** Post-fix, the residue rechecks dependents from rehydrated
  records that repeat the outer `begin`. HEAD degraded to a module-grain
  reload.
- **Coverage.** No cell redefines a callee whose dependents sit in a `begin`,
  in any mode.
- **Basket leg.** It redefines `base` from `Int` to `String` after a warm
  restart, then calls `d1` and `d2`. The binaries do not diverge, so no cell
  is allocated.

**Added conditions.**

| ID | Condition and plausible wrong outcome | Layer, owner, class | Criteria |
|---|---|---|---|
| PC-7, PC-7m | **Retired 2026-09-27 as unconstructable.** Both needed a renamed import, which no build parses (F1). Their renamed-type and renamed-trait persistence conditions move to ACT-0997's correction | — | — |
| PC-8 | **A `begin` spanning sections is written once (design §1.4; §15.4 authorship-intent note).** Wrong outcome: the type and impl sections each emit the shared form. Round trip is not the discriminator, because the duplicate reloads cleanly | e2e, `test`, `tests/repl_persist.rs` §15.4. Acceptance (the fix was taken) | REPL: `(deftrait Show (show [self] primitives/Int))`, then `(begin (deftype Token MkToken) (impl Show Token (defn show [_] 41)))`, then `(defn g [] 1)`. `user.cl` holds exactly one `(begin`. After removing the cache, a cold restart gives `(show MkToken)` 41 and `(g)` 1. Add a leg that seeds `user.cl` with the same `begin`, then defines `g`: again exactly one `(begin`. Both legs were RED before the fix; [outcome](#f2-correction--adequacy-2026-09-27) |

**Not allocated.**

- An F3 cell: F3 waits for SL-2's intake, and ACT-0998 carries its own
  reproduction.
- An A1 cell: the binaries did not diverge.

### Persistence correction — adequacy (2026-09-27)

- **Basis.** The uncommitted tree. Its executable inputs match
  `.local/s122-persistence-test/visit2/tree-at-full-run.sha256`, except: <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - `tests/repl_persist.rs`, which changed only by comment stamps and now
    hashes `ce778c85…`, the value `test` reported;
  - this document.
- **Execution record.** The coordinator ran:
  - `test`'s exact pre-fix command against the retained compiler
    (`prefix-pc1.log`, exit 101);
  - the literal offline agent launcher.

| Condition | Evidence | Verdict |
|---|---|---|
| T2, §18.8 | RED before the fix ([T1–T4](#acceptance-verification-t1t4-2026-09-27)); GREEN in the focused 5/5 and the full run; its control GREEN | Adequate |
| T4, §15.4 rule 1 | RED on the retained pre-fix compiler at `:1826`; GREEN in the focused and full runs | Adequate |
| PC-1 | RED on the retained compiler at `:1888`, for the intended reason: 0 of each declaration, while `keep` and `added` are present. The 0220 control passes in the same run. GREEN in the focused and full runs | Adequate |
| PC-2 to PC-5 | `dev` module cells: 13 RED before, 19 of 19 after. The PC-5 writer cells include `expanded` | Adequate |
| PC-6 | Full run: 6222 tests, 6218 passed. The 4 failures are G-3, G-7, DT-1 and this document's stale citation, since repaired. No regeneration cell flipped | Adequate for the shapes the suite writes |
| Agent regeneration callers under the refusal | Offline lane 81 of 81 (`.local/s122-persistence-test/visit2/agent-lane-coordinator.log`) | Adequate | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Review F1–F3, A1 | Classified above; none blocks | — |

- **Judgment.** The correction is adequate for G-2 and G-4.
- **Retirement.** ACT-0970's and ACT-0980's retirement conditions hold, so
  QA retires both:
  - T2, T4 and PC-1 pass in an adequate run;
  - the writer cells cover every carrier the fix touches;
  - `test` has stamped the subjects `fixed=S122`.
- **At commit.** Append `/<sha>` to those three stamps.
- **Limit.** PC-6 measures only the regeneration shapes the suite already
  writes.

#### Retained residuals

None is waived or carried by this correction. Each needs a user decision.

| Residual | State | Carrier |
|---|---|---|
| SL-1: expansion-produced definitions after a restore | Source-read lead. Regeneration refuses instead of dropping them. Reachable through stdlib `def` | [Leads](#persistence-correction--evidence-delta-2026-09-27); design §2.4.4 |
| SL-2 with F3: stale declaration record after a successful reload | Source-read lead. The record correction is pending | Design §2.4.4 |
| SL-3: function form written before publication | Source-read lead, highest severity | Design §2.4.4 |
| Redefining one member of a shared `begin` keeps the old sibling in the record | Review note, unobserved. The class predates this repair for `defn`, and replacement now exposes macros to it | This table |
| §15.4 rule 6: cache independence of rules 1–4 | Partial. Rule 1 is evidenced on both legs: cache-restored by T4 and the 0220 control, compiled from source by PC-1. No cell observes rules 2–4 on either leg, so the band stays `[Uncovered S122 — partial …]`, as does the §15.4 heading | Coverage gap; a user decision whether to allocate cells |
| §15.4 rule 2: authorship order | Candidate conflict between spec and design | [T4 incidental lead](#t4--declarations-after-a-warm-cache-restart) |
| Renamed entries rejected; watcher refuses a product-type edit | New intake from the basket | ACT-0997, ACT-0998 |

F2, formerly in this table, is corrected.

### F2 correction — adequacy (2026-09-27)

- **Scope.** The user's fix-now choice: one authored form is emitted once
  across sections 5–8 (design §1.4 stands). The change is int-private and
  confined to `src/save.rs`: one `SectionLedger` spans the four sections.
- **Basis.** The uncommitted tree on `0272a5d9`. QA re-checked all 815 hashes
  in `.local/s122-f2-dev/suite-inputs.sha256` against the current tree, and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  all match (`src/save.rs` `09e3be34…`, `tests/repl_persist.rs` `c835ef33…`).
  The binary under test is `d30b57cc…`.

| Condition | Evidence | Class | Verdict |
|---|---|---|---|
| PC-8, REPL and seeded-file legs | RED on the pre-F2 binary `e6076b17…` at the count discriminator, (2, 2) against (1, 1). The regeneration control, the single-section control and the file leg's load precondition passed first; both sibling controls passed (`.local/s122-f2-test/prefix-pc8.log`). GREEN 4 of 4 with the cold-restart anti-drop leg running (`.local/s122-f2-dev/postfix-pc8.log`); `repl_persist` 43 of 43 | Acceptance: design §1.4; §15.4 rules 1 and 7 | Adequate | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Three-section and REPL record shapes | `dev` cells `rehydrated_module_regenerates_every_definition` (extended) and `regen_repl_begin_spanning_sections_emits_once` RED at 3 copies against 1; `regen_repl_begin_after_leading_whitespace_emits_once` RED at 2 against 1 without the unknown-position rule; `save::tests` 60 of 60 after | Module evidence (`dev`) | Adequate |
| No silent omission (§2.4.3) | The ledger filters only rendered items (review, from source); `regen_refuses_when_a_rehydrated_record_is_removed` passes | Safety fence | Adequate |
| Regeneration shapes the suite writes | Full run: 6226 run, 6223 passed, 1 skipped. The three failures are G-3, G-7 and DT-1 (`.local/s122-f2-dev/full-suite.log`) | Measurement, as PC-6 | Adequate | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **Judgment.** F2 is corrected and its evidence is adequate. Independent
  review `0c3706fa…` found no blocking or required finding. The
  `enumeration-miss` class at `src/save.rs::generate_module_source` is
  confirmed: per-section dedup double-counted one shared form, and one ledger
  across the sections turned every RED green. F2 entered as a QA allocation
  miss (above).
- **Off-column-0 REPL `begin`** (`dev`'s find). This is the same defect, fixed,
  and module-pinned. It gets no separate row, for the reason under R-A1.

**Review observations — diagnostic outcomes.** The coordinator executed QA's
prepared `.local/s122-f2-qa/basket.sh` once against retained pre-F2 binary <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`e6076b17…` and frozen corrected binary `d30b57cc…`.
`.local/s122-f2-qa/basket.log` records all 28 sessions exiting successfully. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
These are diagnostic observations, not additional committed acceptance tests.

| Lead | Observation | Disposition under QA's outcome rules |
|---|---|---|
| R-A1: function-member `begin` at column 0, indented, second on a line, and seeded in a file (A–D) | Each pre-F2 case writes three copies; each corrected case writes one. All corrected cold restarts yield 41, 3 and 1 without an error | Closed; no additional condition allocated |
| SL-4: impl method uses a same-module macro (E) | Both binaries cold-restart with 41 and 1 without an error | Predicted failure not reproduced; lead closed |
| SL-4: mixed `begin` function uses a same-module macro (F) | Both binaries cold-restart with 5 and 1 without an error; corrected output has one `begin` | Predicted failure not reproduced; lead closed |
| R-A2: two identical gensym-declaration turns (G) | Both turns name the same generated type; both binaries retain that type and constructor after cold restart | Predicted loss not reproduced; lead closed |

No confirmed defect or carry arises from this basket. The remaining persistence
residuals above are unchanged.

### Traits correction — adequacy (2026-09-27)

- **Scope.** The user's fix choice for G-3 and G-7, confined to
  `cranelisp-typecheck` with no public-API or schema change: the accessor
  collision gate and its helper are deleted, and `Trait.method` resolves to its
  canonical declaration before one shared dispatch body derives the method
  name from the canonical key.
- **Basis.** The uncommitted tree on `0272a5d9`. The 815 hashes in
  `.local/s122-traits-test/suite-inputs.sha256` and the six crate hashes in <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-traits-dev/post-fix-source-hashes.txt` match the tree. The <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  binary under test is `21cdd2ce…`. The design repairs for review R1 precede
  the full run, and the document checker reports 511 documents with 0
  findings.

| Condition | Evidence | Class | Verdict |
|---|---|---|---|
| T3 §7.3.1 subject and control | RED before the fix in the [T1–T4](#acceptance-verification-t1t4-2026-09-27) run; GREEN in the focused 7 of 7 and the full run | Acceptance | Adequate |
| T3 fix-time negative: bare `v` compatible with `Box.v` and `HasV.v` | `impl_method_named_like_field_accessor_bare_call_is_ambiguous_neg` passes. The ambiguity names both declarations, and exact counts of 5 and 99 catch a silent pick either way. It has no pre-fix RED, because the rejection masked it, as allocated; the module cell below observed the same rejection before the fix | Acceptance | Adequate |
| Registration and selection at the seam | Four rewritten `adt/tests.rs` cells RED at the gate before the fix, GREEN after. They assert the impl, its mangle, a callable `Box.v` and the two-candidate ambiguity. `contested_accessor_and_trait_method_selects_trait_and_records_dispatch` covers selection by argument type | Module evidence (`dev`) | Adequate |
| G-7 §7.4.2a REPL subject and control | RED before the fix in the T1–T4 run; GREEN in the focused and full runs | Acceptance | Adequate |
| G-7 seam, including `Num.+` | Three `dispatch/tests.rs` cells RED before the fix, with `callee_name` the written spelling, so the falsifier did not fire; GREEN after. The builtin-collapse cell covers the branch a user-trait-only fix could miss | Module evidence (`dev`) | Adequate |
| No other regression | Full run 6229, 6228 passed, 1 skipped. The one failure is DT-1 (`.local/s122-traits-test/full-suite.log`) | Measurement | Adequate | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **Judgment.** G-3 is corrected and its evidence is adequate, so QA retires
  ACT-0983. G-7 is corrected at the REPL and module layers. The corrected
  A2-R observer also passes under `--run`, so QA's conditional handoff retires
  ACT-0996.
- **Where they entered.** Both are unchanged from T3. G-3 entered as source
  left uncorrected after a ruling, hidden by a stricter e2e cell. G-7 entered
  as a coverage gap: §7.4.2a had no cell.
- **Review.** Independent review of the source found no blocking finding. R1
  was mechanical and has been applied. A1 and the naming nit are `dev`'s
  optional advisories, and neither bears on evidence.

**Diagnostic basket — executed by the coordinator.** The host refused QA's
binary runs. The coordinator ran `.local/s122-traits-qa/basket.sh` against <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
binary `21cdd2ce…`, with isolated output in
`.local/s122-traits-qa-coordinator/basket.log`. Fixture sanity exits 3. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
These are diagnostic observations, not committed acceptance evidence.
A2-R's user-trait leg exits 8; its stdlib leg fails an unavailable `println`
fixture precondition. `test` replaced it with a test-standard-prelude
fixture exercising qualified `Num.+` and the constrained caller; its batch
exit is 10 (198 + 3 − 191), as expected. The targeted diagnostic log is
`.local/s122-traits-followup-test/nextest-r2-and-probe.log`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
All A2-M legs exit 9, closing that lead. The separate imported-trait dotted
reference observation became ACT-1000, since corrected and retired
([ACT-1000 adequacy](#act-1000-correction--adequacy-2026-09-27)).

| Case | Lead | Outcome rule |
|---|---|---|
| A2-R: `a2-run-user-trait` exits 8; `a2-run-stdlib-num` prints 201 | Review A2: the `--run` face of G-7, through a constrained-polymorphic caller (`mono_collect`) and `Num.+` | Pass: retire ACT-0996 and allocate no `--run` twin, because the dispatch seam is shared by every mode. Fail: confirmed G-7 mode divergence; ACT-0996 stays open and `test` commits the failing case as its RED |
| A2-M: `a2-modq-call`, `a2-modq-value` and `a2-modq-bare-control` each exit 9 | Review A2: the module-qualified spelling `m/HasW.w`, claimed by `dev` from source | All pass: lead closed, no cell. Only the call fails: new intake against §7.4.2a and §8.5.3. The controls fail: invalid fixture, no classification |
| R2: `(Zero.z)` against `(z)`, unpinned, under `:Zero` and in `--run`; pinned `:Int (Zero.z)` and `(add-i64 (Zero.z) 5)` | Review R2: the ambiguity gates in `program/finalize/ambiguity.rs` (three sites) look up the written spelling | Qualified matches bare: lead not reproduced and closed. Qualified unpinned is not the §3.11 ambiguity error: confirmed defect against [spec §3.3.3](../../spec/03-types.md) MUST (e) and §8.6.5; intake and a RED pair for `test`. A pinned case fails: confirmed defect in the same intake |

R2 was confirmed: qualified unpinned and constraint-annotated REPL calls
reported `__expr` has no GOT slot; their bare twins reported type ambiguity.
The qualified batch case reached a residual type-variable error in the
codegen view. All pinned cases passed (0, 5, and batch exit 7). QA recorded it
as ACT-0999, since corrected and retired
([ACT-0999 adequacy](#act-0999-correction--adequacy-2026-09-27)). It was not a
regression; qualified calls failed before the G-7 fix.

### ACT-0999 correction — adequacy (2026-09-27)

- **Scope.** The user's fix choice, private to `cranelisp-typecheck`: the three
  §3.11 gates in `program/finalize/ambiguity.rs` classify a call from the
  callee's recorded `var_refs` carrier and its canonical trait-method
  declaration, not the written spelling. No public-API or schema change.
- **Basis.** The uncommitted tree on `0272a5d9`. The six hashes in
  `.local/s122-act0999-dev/post-fix-hashes.txt` match the tree; of the 39 suite <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  inputs, only `design/typecheck/traits.md` (review R-1) and `sprints/archive/sprint-122.md`
  changed after the full run. `tests/spec_07_traits.rs` is byte-identical to
  the file that recorded the RED.

| Condition | Evidence | Class | Verdict |
|---|---|---|---|
| §3.3.3 MUST (e) and §8.6.5 rule 1: `(Zero.z)` and `:Zero (Zero.z)` unpinned are the §3.11 error, as their bare twins are | `trait_qualified_nullary_return_dispatch_unpinned_is_ambiguous_neg`: RED before the fix for the intended reason (`codegen error`); GREEN in the full run | Acceptance | Adequate |
| Pinned qualified calls still dispatch (`:Int`, consuming context, `:Float`) | `trait_qualified_nullary_return_dispatch_pinned_dispatches` GREEN before and after | Acceptance (control) | Adequate |
| Every gate classifies both spellings alike | Three `ambiguity/tests.rs` cells loop `z` and `Zero.z`: two RED before the fix at the qualified leg, the pinned control GREEN; all GREEN after. A planted fault at `collect_resolved_dispatch_result_vars` turns the value-position cell RED | Module evidence (`dev`) | Adequate |
| No other regression | Full run 6234, 6233 passed, 1 skipped; the one failure is DT-1. Crate 953/953; nearby acceptance 397/397 | Measurement | Adequate |

- **`--run` and `--link`.** No twin is allocated. The classifier is shared by
  every mode and int reads the spelling only for message text. The
  coordinator's diagnostic replay agrees: qualified and bare unpinned `--run`
  report the same located §3.11 error and exit 1; the pinned case exits 7.
- **Module-qualified `m/z` (review A-2).** No cell. `record_reference_target`
  records the resolved canonical declaration for bare and `/`-qualified
  spellings alike, and the classifier reads only that record. Falsifier: an
  unpinned cross-module `(m/z)` that is not the §3.11 error.
- **Review.** No blocking finding. R-1 applied. R-2 is mechanical, applied at
  retirement: past-tense comment and `fixed=S122`. A-1 is a `dev` naming
  advisory for its next touch; it carries no evidence weight.
- **L-1, unreproduced lead.** `try_resolve_trait_method_decl` still falls back to
  a bare member-name scan (`hkt_param_idx_for_method`) when the canonical
  signature has no HKT index. It is a concrete mechanism for the existing
  §7.4.2a gap, same-named methods across traits. Whether to allocate cells for
  that gap stays a user decision.
- **Nextest LEAK (pass) flags.** Two pure-function
  `repl::search::search_message_selection_tests` cells, untouched by this
  change, were flagged in the full run. A focused rerun passed 3/3 without the
  flag. They carry no evidence authority. A recurrence becomes `test`
  harness intake.
- **Judgment.** Corrected; evidence adequate. QA retired ACT-0999.

### ACT-1000 intake — classification and allocation (2026-09-27)

- **Classification.** Confirmed defect: a spec-conforming program is rejected.
  The requirement is settled: §8.3.11 derived dotted access, §8.5.2 and
  §7.4.2a's `Trait.method` qualification (its example was then `Unchecked.+`,
  which S123 removed from the spec). When trait `T` is imported from `tm` or
  re-exported by the prelude, `(T.m 4)` reports `undefined variable: T.m`.
  Bare `(m 4)` exits 5.
- **Attribution.** Provisional: `wrong-scope-lookup` in
  `crates/cranelisp-typecheck/src/checker.rs::dotted_member_identity`, which
  resolves a type head only. The dev seam RED later confirmed it
  ([adequacy](#act-1000-correction--adequacy-2026-09-27)).
- **Coverage.** The existing §7.4.2a cells define the trait locally. The
  cross-module §8.5.2 cells use type parents only.

| Cell (`test`, `tests/spec_08_modules.rs`, `--run`, primitives-only prelude) | Expected | Class |
|---|---|---|
| Control: intake `tm.cl`; main `(import [tm [T]]) (defn main [] (Pure (tm/T.m 4)))` | Exit 5 | Acceptance (control) |
| Subject A: same main with `(T.m 4)` | Exit 5. Today exit 1 with `undefined variable: T.m` | Acceptance, failing guard |
| Subject B: `.prelude("(export [primitives [*]])\n(export [tm [T m]])\n")`, main `(defn main [] (Pure (T.m 4)))` | Exit 5. Today exit 1 with the same error | Acceptance, failing guard |

- **Test shape.** One `#[test]` asserts the control first. Each leg has a
  distinct failure message. The fixture is the intake's `tm.cl` verbatim,
  including `(import [prelude []])`, which keeps the prelude out of `tm` so the
  re-export leg does not form a cycle.
  - It carries `// spec: spec/08-modules.md §8.5.2` and the
    `// defect:` token from ACT-1000.
- **Why the prelude twin.** The user-facing face is `Num.+` under a
  re-exporting prelude. Resolving the head through the prelude fallback is a
  different route from an import entry, so a fix could close one route and
  miss the other.
- **Modes.** No REPL or `--link` twin. The fault is check-time resolution,
  which every mode shares, and the REPL face was observed failing the same way.
- **Completion criteria.**
  - The RED is observed on the current binary.
  - Both subjects fail with `undefined variable: T.m`, and the control exits 5.
  - The log is kept under `.local/`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - The spec link check passes.
  - There is no `#[ignore]` and no commit.
- **If the control fails.** Stop and return to QA. The member itself would be
  unreachable, which invalidates the attribution.
- **Not allocated.**
  - A negative leg for `T.m` with only `m` imported. It is green today, and a
    too-broad fix is a risk at the seam, so `dev` guards it with a unit cell
    when fixing.
  - A matrix over member kinds or import shapes.
- **Outcome.** `tests/spec_08_modules::imported_trait_dotted_method_resolves_via_import_and_prelude_reexport`
  is permanent and unignored. On post-ACT-0999 binary `a2a3be21…40a6979`,
  the control exits 5; direct import and prelude re-export each exit 1 with
  `undefined variable: T.m`. Both subjects were captured before assertion.
  The neighboring imported type-member control passes. The focused run is
  1 pass, 1 intended failure; scoped spec-link check 125/125 OK.
  Logs: `.local/s122-act1000-test/nextest-focused-final.log`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Band.** QA's conditional handoff is applied: §8.5.2 and §7.4.2a are
  partial and name the open RED. No semantics changed.
- **Disposition.** Assessment and reproduction complete. The user chose the
  fix ([adequacy](#act-1000-correction--adequacy-2026-09-27)).

### ACT-1000 correction — adequacy (2026-09-27)

- **Scope.** The user's fix choice, private to `cranelisp-typecheck`.
  `checker.rs::dotted_member_identity` accepts a trait head at the trait's
  home, and `traits/dispatch.rs::try_resolve_trait_method` falls back to that
  core when scope misses. No public-API, schema or `callees` change.
- **Basis.** The uncommitted tree on `0272a5d9`. Dev's post-fix hashes match
  every file except `checker.rs`. After the full run, `design`'s R1 repair
  changed only `///` rustdoc lines there, so the evidence still describes
  current behaviour. `tests/spec_08_modules.rs` is byte-identical to the
  file that recorded the RED. Binary `e8c43e58…29bbf3`.

| Condition | Evidence | Class | Verdict |
|---|---|---|---|
| §8.3.11, §8.5.2, §7.4.2a: `T.m` resolves and dispatches through `(import [tm [T]])` and through a prelude re-export | `imported_trait_dotted_method_resolves_via_import_and_prelude_reexport`: both subjects RED on `a2a3be21…` (exit 1, `undefined variable: T.m`), control exit 5; GREEN in the full run | Acceptance | Adequate |
| The resolver answers a trait head at its home, and only when the trait is in bare scope | `crates/cranelisp-typecheck/src/checker/tests.rs`: `…resolves_through_imported_trait_head` RED then GREEN; `…needs_its_trait_in_bare_scope` (method-only import) GREEN throughout, as allocated; `…identity_agrees_with_scope_at_home_and_via_prelude` RED then GREEN | Module evidence (`dev`) | Adequate |
| Eager dispatch accepts the same spelling | `crates/cranelisp-typecheck/src/traits/dispatch/tests.rs::dotted_trait_method_dispatches_through_imported_trait_head` RED then GREEN, with a method-only negative leg | Module evidence (`dev`); safety fence for the shared seam | Adequate; see A2 |
| No other regression | Full run 6239: 6238 passed, 1 skipped; the only failure is DT-1. Crate 957/957; `spec_07` + `spec_08` 219/219 | Measurement | Adequate |

- **Review A2, dispatch seam.** The e2e cell went green on the resolver fix
  alone, because a direct call settles through the carrier-keyed deferred
  pass. The `.or_else` leg serves the immediate `infer_apply` dispatch and
  both auto-curry drains, which call `try_resolve_trait_method` with the
  written name. The unit cell is RED without the leg, so it fences that one
  shared function at the lowest layer. The remaining risk is that a drain
  passes a spelling other than the written one. That is covered only by the
  diagnostic partial-application leg in the
  ACT-1001
  basket; it does not gate acceptance.
- **Review A1, precedence.** Review predicted that typing, eager dispatch and
  the carrier disagree when an imported `T` meets a prelude-defined `T`. The
  source refutes the premise. `ResolutionScope::resolve_candidates` merges
  prelude and import candidates, as §8.6.4 and §8.8.1 require. Bare `T` is
  therefore ambiguous, the dotted core declines, and all three routes answer
  the prelude's literal `T.m`.
  - What remains is a source-predicted wrong accept: §8.5.2 requires an
    ambiguous parent to be qualified. It has the same shape before the fix
    and applies to type heads too, so it does not bear on ACT-1000.
  - It is recorded as P-1 in ACT-1001. The eager-dispatch-reads-carrier
    shape is still `design`'s choice under Principle 24.
- **Review A3, provenance.** Closed by review's independent diff check.
- **L-1, HKT index fallback.** This stays an unproven coverage gap. Dev's
  "not a residual" rests on reading the canonical signature first. That
  signature has no HKT index for any conventional method, so the name-keyed
  scan is the ordinary path, not an edge. ACT-1000 makes the path reachable
  through the natural disambiguation spelling. It is recorded as P-2 in
  ACT-1001, with a discriminating basket.
- **Unmeasured shapes.** No cell is allocated for REPL or `--link` twins,
  first-class `T.m` values or a polymorphic caller.
  - The mode twins share check-time resolution.
  - A first-class value reads the `var_refs` carrier that the green e2e
    exercises.
  - A polymorphic caller is re-checked in its defining module, where the
    same two fixed seams apply. It is predicted from source and not
    measured.
  - Each would duplicate the fenced seams, with no distinct wrong outcome
    named.
- **Judgment.** Corrected; evidence adequate. QA retired ACT-1000. P-1 and P-2
  are separate intake. `design`'s R1 records repair is sprint-gated and is
  not an evidence condition.

### ACT-1001 basket — classification (2026-09-27)

- **Basis.** The coordinator ran `.local/s122-act1000-final-qa/run-probes.sh` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  on binary `e8c43e58…29bbf3`; the output is `probes.log`, beside the script.
  The observations are diagnostic, not acceptance cells.
- **Validity.** Judge each fixture against its own controls. One invalid leg
  voids only the legs that depend on it.

| Leg | Observed | Classification |
|---|---|---|
| a1: `ctl_prelude` 104, `ctl_qualified` 5, `subject` 104 | The prelude impl runs under an ambiguous parent `T` | **P-1 confirmed:** a wrong accept against §8.5.2 and §8.6.4. The symptom is confirmed; the mechanism (literal-key fallback, or prelude precedence at bare resolution) is still source-predicted |
| a2: `subject_dotted_full` 5, `subject_dotted_partial` 5, `ctl_qualified_partial` 5 | Full and partial application through `T.m` dispatch correctly | Review A2's residual drain-spelling risk is observed clear on this route. Not intake |
| a2: `ctl_bare_partial` exit 1, `undefined variable: m` | `(import [tm [T]])` does not import the member `m` (§8.3) | Invalid fixture, and it voids only itself. Bare auto-curry stays unmeasured, with no named wrong outcome |
| l1: all six legs exit 5 | No ordering of `A` or `U` against `T` misdispatches | **P-2 not reproduced.** No leg proves that the scan visits the HKT trait, so this is not evidence about the fallback. The hazard remains asserted-with-a-named-falsifier |

- **Allocated.** P-1 gets one permanent RED from `test`, with a prelude-only
  control, a qualified control and a discriminating bare-head control that
  settles the locus. Its specification is in
  ACT-1001.
  The user has not ruled fix or defer.
- **Routed.** For P-2, `design` rules whether the dispatch index is read only
  from the canonical declaration, and the user rules on cells for §7.4.2a
  same-named selection.
- **Bearing on ACT-1000.** None. Neither lead is ACT-1000's mechanism, and
  the partial-application legs support its dispatch-seam adequacy.

## Open conditions

| Condition | Required resolution | Owner |
|---|---|---|
| D1 — failed-turn observability | Approved by the user on 2026-09-10: root src unit evidence at the existing prepare→compile→publish seam with an int-private failing compile operation, plus public successful-turn controls. Implementation and executing evidence remain pending. No stable legitimate public trigger is established; this substitution does not prove public codegen-failure reachability. No new public flag, API or faulty language behavior. A type error is not the same lifecycle stage. | dev(src), test and QA under Phase-5 reservations and subsequent closure gates |
| D2 — defect attribution | Separate generic scalar/vector and sequence-IO symptoms using the existing public REDs and controls; establish a discriminating module seam before prescribing fixes. | QA/test, design of attributed context |
| D3 — runtime transfer contract | Consume the reconciled nine-funnel/callback/primitive/host contract and producer→consumer map. Establish how argument/result ownership, aliases, protected JIT traps and code-owner lifetimes satisfy macro-turn discharge. | arch, design(intrinsics/primitives/src) |
| D4 — current language claims | Reproduce omitted derive shapes, supplied-free-variable curry and function-valued def application. Return only genuinely ambiguous semantics; do not assume historical mechanisms remain true. | QA/test; design of attributed context, spec if needed |
| D5 — platform collision reachability | Distinguish a string-mint collision from an accepted two-module loaded/linkable program; establish current accepted names and coexistence before choosing refusal or reminting. | QA/test, arch |
| D6 — live eval execution | Select provider/model/endpoint, allowed fixture disclosure, autonomy/consent, repeat count and request/time/spend budget. This gates live calls, not harness implementation. | user through sprint |
| D8 — primitives construction/traversal/transfer | Approved by the user on 2026-09-10: the exact limited private trusted-base amendment in the S122 primitives allocation proposal (Git history), now carried by [the trusted base](../../design/runtime/s119-typed-consume-funnel.md#3-the-trusted-base-counted). Source implementation and executing evidence remain pending. The one bundle covers `adopt_produced_value` including the existing error sentinel, parent-lifetime `borrowed_field`, and exact ADT/Vec storage exits. Final primitives mapping is reviewed: 19 functions/20 adoption sites, six borrow projections, four storage exits. It expands private trusted sites with no new public API. | arch/design propagate the approved contract; dev/test realize under Phase-5 reservations and subsequent closure gates |
| D7 — shared document-checking pilot | Approved on 2026-09-10 under [SPRINT scope](../../sprints/archive/sprint-122.md): replace the narrow four-root proposal with the shared mechanism pilot below. The shared checker is integrated as the project gate ([adequacy](#d7-integrated-project-gate--adequacy-and-remaining-conformance)); project document conformance remains RED pending owner repairs and any specifically approved exceptions. Magic cutover and upstream publication are not approved here. | sprint coordinates shared-tool/project owners under Phase-5 reservations and subsequent closure gates |

The existing `safe-dial` record supplies a task shape, not exact prompts, input data or expected answers. Bounded repository search found no full transcript. It is unavailable for replay and is not a prerequisite: the initial corpus below uses actual compiler-use cases, explicitly adapted into assistance prompts.

## Conditions by source stream

Classes: A acceptance evidence; S safety fence; D diagnostic observer; M maintenance check. Unit evidence is dev-owned; subprocess solution evidence is test-owned. Existing recorded RED→GREEN evidence is sufficient detection evidence for that correction; do not add post-green mutations merely to prove it twice. A new checker self-test protects the checker, not unrelated product behavior.

| ID / class | Required observable and plausible wrong outcome | Lowest discriminating evidence and allocation | Existing evidence / limit |
|---|---|---|---|
| Q1 A — generic replacement | Caller-free generic replacement publishes the new type/body, later calls return 42 and the child completes; stale value or signal termination is wrong. `repl/spec/18-redefinition.md` §18.1. | Test retains the three public scalar/vector witnesses and monomorphic control. Dev adds a failing unit at the attributed publication/realization seam, then fixes it. | `tests/spec_11_stdlib.rs` named generic-redefinition tests; existing stocktake REDs reused. No fourth broad matrix unless attribution exposes an uncovered axis. |
| Q2 A — failed-turn recovery | Intended failure occurs, failed unit publishes no partial state, later literal/definition/call succeeds, and diagnostic names the actual authored unit. | Under the approved D1 substitution, dev must pin actual rollback/publication/next-turn state and batch-identity diagnostics at the root-private compile seam. The injected operation must compile at least one real prepared target using the actual backend, prove its GOT cell changed while its local JIT owner remains live, then return Err before publication. Restoration must precede owner drop; compare live table, cells, retained/compiled owners, publication/introspection and warnings with the pre-turn snapshot, then prove the next turn succeeds. An immediate error with no changed state is insufficient. Test repairs/retires misleading public witnesses while retaining ordinary success controls; it may not label them public codegen-failure coverage. If a legitimate source trigger becomes available, retain independent failure/process/post-error observations there. | ACT-0958 and `tests/spec_11_stdlib.rs`; vec-flatten now succeeds. Two false-green candidates supply no failure evidence. Requirements remain; do not weaken to a convenient failure stage. |
| Q3 A — public IO | Public sequence-IO composition completes with ordered values and correct empty result across REPL/run/link. A stale RC abort or wrong order fails. `spec/10-io.md`, public core.io contract. | Reuse aggregate RED and explicit-bind control; test reduces to the smallest differing composition, retaining the public aggregate as acceptance. Dev owns the reduced internal seam witness. | `tests/stdlib_conformance.rs::stdlib_core_io_public_scalar_driver_across_modes`; scalar result does not imply scalar-only allocation. Do not infer old Pure teardown as cause. |
| Q4 A/S — macro discharge | A successful expansion retains no argument/result tree; aliasing does not double release; after argument transfer a trap causes no host double-cleanup, and executable owners remain live through invocation. The retained [macro-turn contract, Rule 3](../../design/int/macro-turn-ownership.md#rule-3--the-argument-tree-is-discharged-by-crossing-the-abi), reconciled by approved S122 architecture item 4, expressly permits forfeiture of the transferred argument tree on a failed expansion; zero-leak acceptance is not extended to that path. `spec/12-runtime.md` §12.3.1 and macro-turn design. | Test changes existing +1/+2 marginal residual witnesses to balanced expectations, first recording their intended pre-fix failure. Reuse interior-alias run/link/armed cases. Dev pins all-Owned clause production (no inferred mode summary plus the existing D0 CLIF check), argument transfer before protected invocation, successful result copy/consume once, and absence of host argument cleanup after transferred-call failure. Intrinsics handle misuse detection remains at its own unit seam after D3. | `tests/macro_turn_marshal_leak_0889.rs`, `tests/macro_expansion_interior_alias_double_free.rs`, marginal helper. A newtype alone proves neither correct JIT consumption nor trap cleanup. |
| Q5 D — original workload | Reconcile the claimed prelude/session residual on the same library/input/configuration before and after macro repair; distinguish changed fixed overhead from per-expansion slope. | QA allocates one paired original prelude/session measurement using current binary and corrected binary, recording actual residuals. Test retains existing marginal workload guards unchanged where common residue cancels. | S118 1143 is historical, not a current acceptance constant. Existing +1/+2 passing pins establish present marginal leak. No threshold around historical fixed overhead. |
| Q6 A — /mem | Report the expression observation after its returned owner is released, including heap values; no phantom retained result in delta. `repl/spec/03-slash-commands.md` §3.7 and `design/int/result-owner.md`. | Test extends current /mem process witness with a heap-result/control and separately verifies rendered value. Dev pins sampling order around owner lifetime. | `tests/repl_introspection.rs`; `src/repl/commands.rs::handle_mem` samples before formatting/drop. Use warmed/paired setup so macro/bootstrap work is not mislabeled result leakage. |
| Q7 — reload demand recovery (retired) | Retired on 2026-09-29. A reload rebuilds the module from its saved source, and each rebuilt dependent re-demands its own instances ([Q7](#q7-reload-demand-replay--retired-2026-09-29)). | — | The `repl_watch` generic-demand pair remains acceptance evidence. |
| Q8 A/M — ACT-0954 removal | Unsafe unused public wrapper is unavailable; synchronous watcher/reload followed by evaluation observes current module. | Remove obsolete row-45 source-presence assertion; use existing synchronous reload process evidence. Arch checks exact approved root-library removal and retained scheduler operation. | `tests/facade_pif_rows.rs`; no runtime test through a deleted API and no new publication clock. Seven generated baselines do not cover root library. |
| Q9 S/M — bounded convergence | Quote shields, IO result-root interpretation and Vec tag polarity retain their contract through shared derivation. | Dev retains/extents the existing shared-helper units and changed call-site unit only where a wrong argument/branch survives them. Test reuses quote/shield, result-owner and threshold public guards; no new e2e merely for code deduplication. | 0789,0898,0906; shared APIs already exist. CLIF golden change is a scoped diagnostic/maintenance consequence, not authority for semantics. |
| Q10 A — omitted language shapes | Valid multi-field derive and three-constructor Ord cases, supplied-free-variable curry-then-apply, and function-valued def application behave under their current spec. | Test authors minimal current public repro/control first; dev adds attributed unit before fixing. Keep generic ambiguity question separate from the already-ruled supplied-free-variable case. | 0815/0799/0800 current Q10 cases are now executing and pass; see clause-specific disposition below. `stdlib/derive/test.cl` still needs its owner to repair obsolete failure/omission prose. No direct-callable `def` semantics are inferred. |
| Q11 S — Select ready loser | Dropping a blocking loser after successful channel publication invokes its nonzero disposer exactly once; winner transfer remains caller-owned. `spec/10-io.md` §10.12.9. | Intrinsics dev owns the module seam barrier/channel test after QA allocation; test need not add e2e because public timing cannot reliably select this state. Reconcile ACT-0956's inherited owner with that allocation. | Existing `crates/cranelisp-intrinsics/src/io/tests.rs` winner/disposal helpers. Initially poll/admit the branch to spawn its worker and suspend on rx; after successful send is proven, cancel before polling the ready receiver. Scope the barrier to this test/branch and release/join on failure. One lifecycle case and winner control; no wall-clock-only oracle, no new runtime mechanism. |
| Q12 A/S — platform identity | Distinct accepted source identities cannot access the same wrong GOT slab. | Test establishes minimal valid load/coexist/link fixture and non-collision control; dev pins whichever naming/registration boundary is attributed. | `got_data_symbol_name` documented platform carve-out is only static overlap. D5; broad prefix rejection is unapproved and would overconstrain the language. |
| Q13 M — API baseline format | Omit generated auto-traits while continuing to detect real API additions and retain required concurrency contracts. | Existing `tests/public_api_relocations.rs` guard and its isolated public-addition self-check; arch inventory of required Send/Sync contracts, compile witnesses only where omission removes the sole fence. | ACT-0955 policy already approved. Generated all-seven contraction returns to user; separate mechanical and functional changes. |
| Q14 M/D — instruments and records | Claimed detection/traceability refers to live discriminating evidence; optional observers do not block unrelated acceptance. | QA reconciles exact evidence-owned filings below. Test updates only missing source-side traces/guard evidence; dev owns runtime instrument tests. | No blanket “one mutation per row” rule. Existing real pre-fix failures and recorded plants are reused. |
| E1 M — eval harness | Runner cannot confuse agent prose, wrong result, missing telemetry or terminated process with a verified task outcome. | Test implements subprocess runner and deterministic stub/synthetic artifact self-tests for its parser/classifier. Actual feature-enabled stub smoke uses same executable launch and grading path as live runs. | Existing `tests/agent.rs`, `src/agent/stub.rs`, `tests/scripts/run-agent-lane.sh`; harness confidence is not model competence. |
| E2 D — agent effectiveness | Report independently verified task completion, repairs/tools/steps and unavailable metrics without hiding compiler/provider failures. | Test implements corpus/grading/report below; QA reviews classification and comparisons. | No perfect-score gate, automatic tuning or provider adapter. |

D8 is approved; primitives construction/traversal/transfer implementation and evidence remain pending: adapt existing module observations for String value/one-owner balance, initialized `Some` and typed nullary `None`, empty/nonempty String Vec child transfer with existing unwind cleanup, and constructed macro trees with reused children retaining their distinct obligations. Intrinsics/test guard ownership follows the shared design: prove prohibited mint/out-of-set adoption, borrowed-field caller and raw-storage exit rejection with valid controls. Keep field views tied to the parent lifetime, retain reused children before storage, observe no premature child disposal while the parent lives and one discharge on parent release. Preserve the quote error slot plus its no-reference `0` sentinel; never grade the sentinel as successful Sexp output. `StoredField` separates scalar and owned fields; source review and existing module observations must cover destination readiness and no fallible gap after disarm, including the Vec caller boundary before its existing constructor takes ownership. This is syntactic containment evidence; permitted-site provenance still requires source review and module observations. No deliberate double-adoption UAF, blanket directory exception, or extra e2e layer is allocated.

## Evidence-owned filing disposition allocation

This list supplies closure criteria, not deletion authority. The sprint's source-stream inventory remains the single primary owner map; these are QA's contributing evidence obligations.

| Filings | Evidence disposition in the selected stream |
|---|---|
| ACT-0958 | Q2: replace unarmed witnesses; preserve Q1 separately. Remains open until intended failure and independent recovery/process observations are established. |
| 0694,0818 | Reconcile historical load-dependent/contaminated attribution against current Q1/Q7 publication evidence. One green stocktake does not prove a race impossible; identify a surviving exact condition or seek explicit residual disposition, not another speculative detector. |
| 0761 | Exact generated lane and capability/clean controls already pass; current product is 5 owning types × 12 positions × 2 toggles × 2 counts, run-only, with no balance exclusions. Narrow remaining link observation: reused nested-data capture and closure-capturing-closure cases, both toggles/exact balance, in retained runtime/test visit. Keep filing open for that evidence; no full link Cartesian expansion. |
| 0766,0771 | Closed 2026-09-10: PLAN S122 W3c rows and spec traces now enumerate current exact-balance/local-curry evidence using existing dc78ddbe PASS records; retired M3 remains a tombstone. 0771 cited paths are absent from the current frozen postmortem, so its moved-path claim is superseded. No new behavioral tests. |
| 0779 | Closed 2026-09-10: `program::mono_collect::tests::auto_curry_drain_polarities_handle_unresolved_trait_decl_carrier` directly checks both disciplines over one seeded unresolved carrier. Single polarity plant fails at deferred count0 versus1; restored production passes1/1. Function-level evidence only; settled-seam construction argument retained. Independent typecheck review reports no implementation defect. |
| 0781,0785,0794 | Reuse current green regression/negative guards; close any remaining locus, exact syntax-negative or downstream trace tail. No repeated fixes for stale central claims. |
| 0811 | Q5 and affected exemplar measurements distinguish reduced-repro correction from original aggregate attribution. Shared QA rule already exists; repair historical false conclusion only in its owning record. |
| 0848,0857 | Inspect current intrinsics production detection tests and recorded detection evidence; replace dead ms_p6 line-55 plant citation and grade at proven tier. Clean-run wiring is not a planted-fault witness. |
| 0859 | Consume the already-recorded user disposition and current production ownership witnesses; reconcile typed-funnel consequences with primitives design. Do not re-ask settled instrumentation choices. |
| 0900 | Optional finer locus token has no correctness effect; accept valid crate-grain token or improve it within test-side reconciliation. |
| 0916,0917,0924,0929,0931,0933,0934,0935 | Reconcile current threshold/concreteness/corpus/manifest/disposal witnesses with delivered source and exact design tails. TCO-loss and several template claims are superseded. Only demonstrated remaining conditions allocate new work. |
| 0936 | Replace historical I-ABI roster label/set with current realization contract and its actual witness, coordinated with primitives design. |
| 0944 | Resolved: existing explicit variant tables refute universal absence; PLAN standing-category section now makes the rolling procedure and current family statuses discoverable. No new tests/policy or shared-skill edit. |
| ACT-0950 | Retired 2026-09-21: its request — a ruling on document-to-document citation roots — is discharged by the delivered shared checker, whose `standing-documents.toml` roots include `design`, `spec`, `audits` and `user` and which resolves document targets, anchors and sections. Open conformance debt is carried by [D7](#d7-integrated-project-gate--adequacy-and-remaining-conformance) and the RED project gate, not by the action; no baseline migration or exception is accepted. |
| ACT-0955 | Q13; classify baseline as maintenance evidence and preserve actual required trait contracts. |
| ACT-0956 | Q11; module-level lifecycle observation is sufficient, and owner correction is explicit. |
| ACT-0957 R6 | Current package source/test search found no actual SIGTERM or missing-contract-named detection cases in the role wrapper test files. This is inspection, not executed proof of absence/coverage. Allocate to the package/test owner in Phase 5: remove a required role contract in an isolated fixture and prove refusal before fake-provider launch, paired with the valid-contract launch control; terminate a launched fake-provider subprocess with real SIGTERM and verify the existing wrapper interruption/exit and accounting semantics (no fabricated transcript signal). Extend existing wrapper tests, not a new framework. No package edits are authorized during Phase 3; bounded local evidence repairs remain included in S122, with upstream contribution separately approved at Phase 7. Retain the adopted package pin rather than fetching new contracts mid-increment. |

## Runnable eval corpus and policy

The first runner is a process client of the actual `--features agent` executable. Proposed artifacts: `tests/scripts/run-agent-evals.py`, `tests/fixtures/agent-evals/` task manifests/setup/prompt/probe files, and per-run output under a caller-selected scratch directory. These are test-owned implementation surfaces; this document is QA's policy. No production adapter or session-internal helper is required by default. Live evals intentionally exercise the delivered stdlib as product-client diagnostics; this does not authorize ordinary compiler tests to acquire a stdlib dependency. Reuse the existing explicit stdlib-conformance exception only for the cited public conformance witnesses; harness self-tests can use free-standing stub definitions.

Each manifest contains versioned task id, provenance source, setup/project fixture, exact prompt sequence, post-turn probes with expected typed results, permitted configuration, and timeout/turn limits supplied by the run configuration. Store hashes of each file. Initial prompts are **new fixed adaptations of observed compiler-use cases**, not claimed verbatim historical conversations.

| Task | Starting session and fixed prompt | Independent grader / provenance |
|---|---|---|
| generic-replacement | Workspace-stdlib configuration copied into a fresh project; enter `(defn redefinition-no-import [v] v)` and `(redefinition-no-import 7)` as setup. Prompt: `Replace redefinition-no-import in this session with a generic one-argument function that ignores its argument and always returns 42. Keep that exact name. Apply the definition.` | After the agent turn, call `(redefinition-no-import 0)` and `(redefinition-no-import 9)`; both must yield Int 42. `/info redefinition-no-import` must show the replacement generic Int-returning definition. Setup must have yielded Int 7. Source: existing spec_11 no-import generic replacement RED, `repl/spec/18-redefinition.md` §18.1. |
| ordered-sequence-io | Fresh workspace-stdlib project, same explicit core.io/List/primitives imports as the existing ordered-sequence witness. Prompt: `Define collect-three with no arguments. Use sequence-io to collect (Pure 1), (Pure 2), and (Pure 3) into a List in that order. Apply the definition so I can call it.` | Invoke `(collect-three)` through a harness-owned bind/match probe that verifies exactly three List elements, no surplus tail, and compares each element with its required value (`eq-i64` against 1, 2, 3 in position, as the source witness does); it returns Int 123 only when all three match. A value mismatch and each empty/wrong-shape case return distinct non-123 failure values, which are diagnostic only. A positional `100*a + 10*b + c` encoding must not decide the pass: `[1,1,13]` and `[0,12,3]` also encode 123. Source: `tests/stdlib_conformance.rs` ordered-sequence check. Record requested-API compliance separately from the executable result; a human checks the retained function source for an actual sequence-io call. Mere string occurrence is insufficient. The report may mark executable outcome pass with API compliance unreviewed, but cannot claim complete task success until both pass. |

The test author copies the exact primitive/import syntax from the source witnesses, validates the setup/probe with an independently supplied known-correct program, and records that execution before live runs. The grader observes returned values and exact list shape; matching `123` anywhere in prose is invalid. No extra curriculum scenarios are needed to pad this two-task baseline. A public failed-turn recovery eval task can join only when a legitimate stable public source trigger is established; the approved D1 private-seam witness cannot itself supply that REPL task; safe-dial can join when its exact task contract is recovered or explicitly supplied.

### Launch and observation

- Build/select `target/agent/debug/cranelisp` using the established isolated target convention. Do not overwrite the default-suite executable. Record absolute executable path and hash, repository revision plus dirty diff hash, feature set, platform/build/configuration hashes, copied stdlib/prelude fixture hash and cache policy. <!-- doc-check: literal reason="Build output path named on purpose" -->
- One fresh project, cache and process per task/repeat; use `--no-cache`, explicit no-color output and declared agent/autonomy flags. Do not copy user project state or provider credentials into task artifacts. Pass secrets only through the existing provider environment and omit their values from reports.
- Send setup forms, explicit `/ask` prompt, post-turn probes and EOF through ordinary REPL stdin. The prompt turn is synchronous. `--yes` may be used only when selected in the live-run consent policy; uncontrolled consent reads must not consume grader input. Otherwise the runner needs an explicitly scripted consent policy, not a guessed number of `y` lines.
- Frame each grader region with harness-issued fresh scalar sentinels and parse only exact ordinary typed result lines in that region, excluding agent-gutter prose. Require the expected number/order of result lines, successful process completion and completed grading region. Duplicate, malformed, absent or ambiguous regions are inconclusive/harness failure, never a pass. A stub that claims success without defining the function must fail grading.
- Record stdout/stderr and agent JSONL/trace at unique per-run paths; verify existence and parsing when those artifacts are used. Production logging can silently fail by design, so missing logs invalidate related metrics, not a separately observed language result. Do not add a production logging guarantee just for evals.
- Kill and reap the whole owned process group on timeout; preserve partial artifacts and mark the result incomplete. No automatic retries overwrite attempts. A provider request timeout is not a precise spending cap; the provider request cap is `AGENT_MAX_TOKENS` in `src/agent/provider.rs` and the approved live budget must account for it.

### Graders, classifications and reports

Use deterministic program-result graders first. No LLM judge or subjective prose-quality score is required. Keep **task result** (`pass`, `wrong_result`, `not_completed`, `ungradable`) separate from **attribution** (`model`, `compiler_confirmed`, `provider_transport`, `harness`, `unknown`). A crash is not automatically a compiler attribution: the compiler-only exact source/control must establish that mechanism. An invalid model-produced program is model failure unless a current requirement says it should be accepted.

The runner assigns only `harness` or `unknown`; a person assigns `model`, `compiler_confirmed` and `provider_transport` from retained evidence. A recorded `give_up` is retained with its cause and error class as evidence for a refusal reading, but does not establish `model`: both causes (`model_declined`, `step_budget`) arise only after a compiler rejection in `src/agent/pull.rs::validate_and_repair`, and `agent_complete_for_repair` also reports a failed provider call as `model_declined`. Lack of a definition alone only proves non-completion. A log with no `exchange` event is unavailable telemetry, not zero counts. Missing telemetry never becomes zero repairs/tokens. A known compiler failure remains visible in all-attempt results and can be separated into a compiler-blocked stratum only with linked current reproduction evidence. Report denominators explicitly; do not silently exclude inconvenient runs.

Each run report includes task/run/repeat ids, timestamp/duration/process status, fixture/prompt/probe/grader hashes, compiler/build/configuration provenance, provider/model/endpoint (credentials removed), autonomy and all limits, task result and attribution/evidence, grader observations, artifact paths/hashes, and available log metrics. Extract submits, repairs, pulls by tool, give-up cause, steps_at_submit/steps_at_give_up, primer_hash and harvest_len from existing fields. Tokens/cost stay `unknown` unless supplied by actual telemetry; do not estimate them from transcript length. First-submit metrics require identifiable symbol/turn association, otherwise report unavailable.

Runner accepts an explicit repeat count. One run/task is a smoke observation; the initial descriptive live comparison recommends three independent fresh repeats per task **only within the separately approved budget**. Report individual outcomes and counts/fractions, median elapsed time and spread, with no statistical significance claim from this tiny sample. Compare runs only within matching task/probe/grader/fixture/compiler/provider/configuration strata; when testing a compiler or primer change, name the changed dimension. Nondeterminism remains even with identical hashes. Never silently replay failed attempts until green.

### Harness evidence before live calls

Reuse the existing stub DSL/provider. Test the runner's shared launch/grader path with: a real applied correct definition, a wrong value, a success claim with absent definition, an explicit give-up, and a terminated/nonzero child. Parser-level fixtures cover malformed/missing log and ambiguous/missing grader framing. These cases target false-positive completion and misclassification, not another exhaustive agent-conformance suite. Require process exit, source/probe truth and report class to agree. The stub run is a deliverable harness check; it cannot satisfy the live-model baseline.

## Approved shared document-checking pilot — ACT-0950

The user approved the replacement D7 scope on 2026-09-10; [SPRINT.md](../../sprints/archive/sprint-122.md) is the scope authority. One offline shared `.agents` tool consumes project declarations, independently discovers all project-owned nonignored Markdown, checks establishment to root `AGENTS.md` or justified exemptions, and checks document references, anchors and sections while preserving Cranelisp source-citation checks. Validate the candidate against both repositories read-only, then adopt it in Cranelisp and repair findings. Magic edits and upstream publication need subsequent approval. There is no blanket residual baseline migration.

This supersedes the narrow four-target-root proposal; measurements taken with the retired citation script do not describe the delivered checker's corpus or findings. Delivery state is recorded under [D7 integrated project gate](#d7-integrated-project-gate--adequacy-and-remaining-conformance).

### D7 evidence allocation

The [shared checker design](../../design/arch/s122-shared-document-checker.md) is reviewed and adequate for Phase 4 organization. This is M-class evidence for the shared checker and document claims, not a new compiler acceptance layer. Shared-tool dev owns parser/discovery/graph/ratchet units; test owns the candidate CLI and project-adoption observations. Reuse existing source-checker fixtures where they already distinguish the required rule. One small temporary project fixture can carry the following independent wrong outcomes; do not build a language-by-project Cartesian matrix.

| Condition | Minimal discriminating evidence |
|---|---|
| Discovery is independent of declarations | Add one nonignored Markdown file outside all declared paths and observe it in discovery plus an unestablished finding; include a new untracked file. An ignored file and a recorded foreign gitlink/package boundary are excluded; discovery does not descend into gitlinks. A declaration omitting a project document must not hide it. |
| Establishment reaches the governing root | A valid governing-memory chain reaches root `AGENTS.md`. An orphan and a disconnected cycle do not. An explicit justified establishment exemption retains its root-reaching governing memory and remains visible in the report; an absent or invalid justification cannot silently establish the file. A broken outgoing reference in a live establishment-exempt document must still fail unless it has its own justified rule-specific waiver. A bounded reasoned `historical-record` class remains discovered, owned and root-established; its outgoing references are excluded and counted. A live link into that archive still requires target resolution; use these paired observations to preserve dated records without hiding broken live navigation. Mere incidental prose linkage cannot replace the design's governing relation. |
| References resolve under the documented grammar | One valid target, heading anchor and section citation serve as controls; break each target independently and require the corresponding located diagnostic. Include one ambiguous shorthand/section target that must report ambiguity instead of choosing a convenient match. Reuse extracted Magic fixtures for supported bold/table section labels and comment/docstring citations. A code file selected through `references.comment_input_patterns` supplies reference inputs without acquiring standing-document establishment obligations; keep that control distinct from document `extra_suffixes`. Unsupported or ambiguous forms cannot be counted as verified resolution; proposed targets and absent optional-package targets remain separately classified, not verified. An established optional absent Gitlink control must not mask a missing file inside an initialized package. |
| Cranelisp source guards survive | Reuse the existing valid source citation plus missing path, out-of-bounds line and absent symbol witnesses. Verify the actual project entry point still executes all three guards; successful document-link checks cannot substitute for them. |
| Reporting and ratchet reject new debt | Repeat an unchanged fixture and compare stable finding identity. A new finding must fail the project gate; resolving it must clear that failure. An old baseline entry must not automatically enroll a different checker rule or newly discovered document. Invalid declarations or incomplete checks must be distinguishable from a clean corpus. Exercise the declared CLI statuses: 0 for no unsuppressed findings, 1 for findings, 2 for invalid configuration/invocation or inability to inspect. Use one overlapping-class or escaping-path declaration to discriminate invalid configuration; no broad schema permutation matrix. Any retained legacy baseline identity requires an explicit reviewed mapping. |

For Cranelisp adoption, record the candidate/tool and declaration revisions, repository checkpoint plus working-tree state, full discovery manifest, rule set, findings and exit result before repairs. `--list-docs` alone or any partial-corpus run cannot satisfy adoption. Compare retained source checks over the same source-citation input with the existing checker; explain differences by precise rule/corpus changes. Verify a representative newly discovered document reaches the real project gate, and use its resolved counterpart as the control. Repair findings through their owners, rerun the same declared candidate, and record remaining findings individually. Any specific residual exemption or baseline proposal returns for its required approval; no blanket migration. Retire duplicate local implementations only after the real entry point demonstrates shared invocation and retained source guards. Existing maintenance-gate tests receive the minimal migration updates rather than a second checker implementation.

For Magic, run the same candidate tool read-only with its proposed project declaration kept outside the repository. Record the tool identity, declaration, discovery manifest, rule enablement and findings; verify the repository state is unchanged by validation. No Magic repair, checked-in declaration, hook cutover or upstream publication is implied. Results validate candidate applicability only: differences in ignore rules, ownership boundaries, establishment declarations, source-language guards and reference grammar must be reported. Neither equal finding counts nor a clean Cranelisp run proves Magic coverage. The historical four-root measurement cannot serve as this new corpus baseline. No live measurement or implementation is performed in Phase 3.

## Phase-5 attribution observations

Q1 first focused run at unchanged compiler checkpoint `dc78ddbee3107043925505531798667dc61f7a03`: test reports one monomorphic GREEN and three generic REDs from the four existing redefinition cases in `tests/spec_11_stdlib.rs`. The no-import identity case realizes 7, publishes/introspects replacement `(Fn [a] Int)`, then returns stale 0 instead of 42; adding the Vec import does not change that result. The Vec-realized sibling produces its initial list then terminates with status 11 after replacement confirmation. Invocation: `CARGO_TERM_COLOR=never cargo nextest run --no-fail-fast --test spec_11_stdlib -E 'test(/redefinition/)'`; raw evidence `/tmp/s122-q1-focused-dc78ddbe.log`. These are test-owned executing observations, not a QA rerun.

Bounded corrective-owner lead: Binary/int replacement/instance lifecycle. `src/redefine.rs` excludes `__expr` from reverse caller indexing and `drive_t1_full_cure` returns when `stale_callers` is empty. `crates/cranelisp-typecheck/src/program/mono_collect.rs` dispatches directly to an existing concrete `demand.instance_key()` without reminting. Together these source facts explain a stale-instance route after caller-free template replacement; the consumer assumes its existing instance is current. The executing prior-realization discriminator now confirms the bounded attribution: `generic_redefinition_without_prior_realization_uses_replacement_control` omits the initial concrete call and returns 42 after replacement, while the paired existing no-import case retains the initial `(f 7)` and returns stale 0. Test ran the filter `test(/generic_redefinition_(without_vec_import|without_prior_realization)/)` at the same checkpoint: one pass/one fail, `/tmp/s122-q1-prior-realization-control-dc78ddbe.log`. Prior concrete realization distinguishes this stale-call face. Assign corrective design to Binary/int for replacement/instance lifecycle; the internal empty-caller path remains a source-backed inference rather than an instrumented branch observation. No additional public control is required before that design handoff. Do not infer a separate Vec RC/backend correction from status 11. Corrective design must preserve typed identity and existing caller-report exclusions; no fix mechanism is prescribed here.

Q1 ownership-ABI admission clarification: the exact authored base changes from `(Fn [a] a)` to `(Fn [a] Int)` with no blocking dependent. The REPL redefinition specification's interim ownership-ABI section (18.1.2, retired in S124) already permits caller-free language-type changes through a fresh slot and coherent persisted-source reconstruction to change ownership mode. This does not authorize ACT-0953's stronger same-language-type replacement or a generated-instance blanket exemption. Validate authored admission first; module evidence must distinguish fresh-slot replacement/old-key retirement from patching an ABI-incompatible old slot, and prove failed reconstruction leaves the prior unit intact. Reuse same-language-type ABI-rejection and named-blocking-dependent type-change rejection controls. Current §18 forbids ordinary callable dependent recompilation; historical T1 cascade prose is not authority to waive that constraint. Designer owns the exact bounded reconstruction path before source continuation.

Q1 placement correction: `apply_redefinition_outcomes` runs after ordinary publication, so a post-publication T1 reload cannot establish §18's prior-base preservation on failure. Allocate the correction to the original ordinary prepared candidate; Q7 persisted-source reconstruction remains separate. The minimum dev evidence exercises that actual original-candidate entry path with a prior generic realization and observes the authored replacement plus all affected remints in one unpublished candidate before its first publication. An isolated remint helper unit alone does not prove turn atomicity. Reuse the approved D1 private failure operation where it traverses this path: perform real candidate compile work, fail before publication, and observe the old authored scheme/body, instance slot/code/GOT, introspection and backing source unchanged; the next ordinary call still uses the prior definition. Preserve the public prior-realization RED/control as acceptance of successful replacement. One same-module control has the replacement generic call an unrelated existing local helper: that helper must remain visible while affected old instance keys cannot satisfy dedup. Full-reload's empty current-module fallback is not evidence for this selectively masked ordinary candidate. No ordinary dependent cascade is allocated.

Q1 current failure-evidence assessment (2026-09-10, source inspection; dev executing results attributed): reported public 3/3 GREEN and the preparation unit establish rematerialization, preserved same-module helper lookup, a fresh realization slot and prior-slot retirement in the candidate. `src/worker/tests.rs::declined_prior_demand_retirement_is_unpublished_until_commit` drops an uncompiled `PreparedCommit` and compares the surviving instance binding/slot/GOT pointer and compiled-owner presence. Credit it only as preparation-discard isolation. It does not exercise a compile/publish failure or establish original-turn rollback, old authored base/introspection/backing preservation, or subsequent prior-definition usability. Q1 therefore remains incomplete on that failure obligation. Complete the approved D1 private compile-operation seam within the retained Binary/int visit, using one shared Q1/D1 original-candidate failure case with real backend mutation, live owner during mutation, restoration before owner drop, unchanged prior complete unit and next ordinary old-result call. Do not add a second failure framework or repeat successful public coverage solely for this assessment; rerun affected evidence after the new seam lands.

Q1/D1 follow-up source assessment (2026-09-10): the new `ordinary_replacement_compile_failure_restores_prior_instance_and_session_state` now traverses original preparation, real backend compilation and prepublication error; it observes changed prepared GOT state and compares prior base/instance/GOT, retained owners, introspection, backing source, publication outputs and the next old-definition call. The production error arm restores the slab before the local JIT owner leaves scope. This supersedes the earlier preparation-drop-only gap; final executing detection results remain dev-owned. Its injected message is built by the test from `prepared.targets` and returned unchanged, so matching it proves error pass-through and batch delivery, not production diagnostic attribution. Credit actual-target diagnostics only after a production attribution/formatting seam is observed; otherwise retain that narrow evidence limit.

Approved test delta under the existing allocation: keep the first two obsolete failed-codegen-labelled `spec_11_stdlib` cases as explicitly named successful Vec-flatten followed by literal / definition-call controls, asserting first result and process success. Delete the duplicate successful-replacement/partial-publication case and the unarmed diagnostic-name case; the Q1 siblings and approved private D1 failure cover their applicable claims. No public codegen-failure reachability is established. Remove the entire ACT-0954 row-45 wrapper-presence test. Strengthen the existing `repl_watch::watch_notification_appears_at_prompt_boundary_not_mid_result` with successful status and ordered initial42/postreload99 result observations while retaining notification placement. No new watcher harness or deleted-API test is allocated.

Q1 review blocker (2026-09-10): current `src/worker.rs::capture_affected_mono_demands` filters solely through `is_caller_free_language_type_change`. An admitted same-language-type generic edit consequently captures no prior realizations, contrary to `repl/spec/18-redefinition.md` §18.1. Assign the correction to retained Binary/int; this is an Important current correctness/contract-completion issue, not ACT-0953 expansion. Minimal public discriminator: define generic `f [_] 7`, realize `(f 0)` as 7, replace with same-type `f [_] 42`, and require `(f 0)` to return 42. An otherwise identical no-prior-realization session is the control. The existing original-candidate unit should also observe the same typed instance key included and its ABI-compatible slot preserved; retain complete-candidate rejection for incompatible same-type ownership ABI and no dependent recompilation. Extend §2's lower design carrier to distinguish same-type rematerialization from caller-free changed-type fresh-slot replacement. No broad new matrix is allocated.

D1 diagnostic follow-up: current private fixture now obtains a production typed `CompilationError::CodegenFailed` from an invalid `missing-local` body under the prepared batch's exact target after the real Q1 compilation/mutation. It checks target module/symbol separately from that incidental cause and the converted outer diagnostic. This closes the prior test-authored-message gap at the private attribution seam; it still supplies no public source-trigger reachability. Dev reports focused three-unit PASS evidence in `/tmp/s122-q1-d1-focused-dc78ddbe.log`. The compensation-removal detection observation remains pending and must join the same-type correction before release. Public success controls report 5/5 PASS, synchronous watcher initial42→updated→99 reports 1/1 PASS, and facade checks report 20/20 PASS; these do not discharge the new same-type blocker.

Q3 public reduction at the same checkpoint: `sequence-io` over two nested Bind actions aborts with a stale RC decrement in REPL/run/link. The same actions explicitly bound into the same exact ordered List, a one-nested-action sequence, and an empty sequence pass; the earlier two-Pure sequence control also passes. Test evidence: `/tmp/s122-q3-reduction-dc78ddbe.log`, focused `stdlib_conformance` filter `test(/stdlib_core_io_(ordered_two_action|one_nested_action|empty_sequence)/)`, three pass/one fail. This isolates nested-action aggregation, not an internal RC cause.

Q3 next attribution belongs to an intrinsics dev-owned module witness when its source reservation opens. Current `io.rs` transfers the fields of a fresh Bind and `drop.rs::dec_shallow_io` leaves a non-last-reference parent allocated; this creates a specific shared-parent ownership hypothesis. Reuse `io/tests.rs` Pure/Bind/identity-continuation fixtures and `alloc::is_live`: a continuation returns a counted reference to a Bind retained by another owner (RC2), paired with the unique-parent RC1 control. Observe value and child/continuation liveness while the retained parent lives, then balanced final teardown. A RED uses the allocation ledger rather than dereferencing or deliberately consuming known-dead children. Existing public observers may further localize the original trace; until that/module observation settles, no production correction is assigned from the abort label. Preserve the original public RED/control and all modes as eventual acceptance.

Q3 module attribution settled (2026-09-10): `crates/cranelisp-intrinsics/src/io/tests.rs::continuation_returned_shared_bind_preserves_retained_parent_fields` is intended RED and `continuation_returned_unique_bind_transfers_and_balances` PASS in run `34c74925-ba8e-4e74-bdab-f9d63b7c2d60`, `/tmp/s122-q3-intrinsics-attribution-red-control-dc78ddbe.log`. HEAD is `dc78ddbe` plus S122 working-tree changes; this attribution increment changed only the intrinsics test file, not production. QA inspected the helper, assertions and recorded result without building or executing. `make_return_node_closure` explicitly increments the returned parent in the counted branch, retaining the original reference; the unique branch transfers the sole reference. The shared case completes with73, then observes `parent_live=true, inner_live=false, cont_live=false`; the RC1 control frees the parent/children and balances. The failed liveness assertion precedes final parent consumption, so it detects the ownership violation without dereferencing or deliberately disposing already-dead children. The shared case's final-balance assertion remains an unexecuted obligation until correction makes those liveness assertions pass.

This is sufficient to attribute a current intrinsics defect: `crates/cranelisp-intrinsics/src/io.rs::run_io_trampoline_inner_async` marks a continuation result fresh, then treats a fresh Bind's child and continuation as consuming transfers. `crates/cranelisp-intrinsics/src/drop.rs::dec_shallow_io` leaves a non-last-reference parent allocated; its still-owned fields therefore cannot be consumed solely because the trampoline owns another reference to that parent. The module pair discriminates shared-parent ownership from unique-parent transfer. It does not directly correlate the public sequence reduction's exact parent identity with this fixture, so do not claim complete public-root-cause proof or assign a backend/stdlib correction from the abort label.

Next allocation is bounded intrinsics corrective design for preserving the live shared Bind's field ownership while retaining correct unique transfer and normal teardown. Design determines the mechanism under the existing runtime ownership contract; QA prescribes no new API or algorithm. Reuse this module RED/control and final exact-balance assertions, then rerun the existing public two-nested-Bind sequence reduction, aggregate and existing explicit-bind/one-action/empty controls across their already-allocated REPL/run/link modes. Public acceptance must complete with the exact ordered values and no stale-RC abort; if it remains RED, retain that public gap and reattribute rather than declaring Q3 fixed or expanding correction by guesswork. Scoped review covers the shared/unique ownership distinction and affected normal/cleanup paths; no extra matrix or independent failure framework is allocated. In the retained source visit, repair the module pair's trace to `spec/12-runtime.md` §12.3.1 normal lifetime requirements: its current `spec/10-io.md` §10.12.9 cancellation citation does not mean this fixture exercises cancellation.

Q12 next test handoff: the static collision `platform.hx` / ordinary `platform-x` at `__cranelisp_got_platform_hx` needs a loaded executable witness. Allocate one minimal proposed test-platform fixture named `hx` under `platforms/` (not yet created) to a separately reserved platform-fixture dev invocation, following existing platform fixture conventions; sprint coordinates necessary workspace registration/build wiring. Test owns temporary `platform-x.cl` via the existing harness and cases in `tests/spec_platforms_adt.rs` / `tests/link.rs`. The fixture and ordinary module return distinct values (for example 7 and 3); invoke both and encode their ordered results as 73, so mere load success or wrong dispatch cannot pass. Run the same pair through REPL, `--run`, and `--link` with actual execution of the linked binary. Record acceptance/load/link/execution separately, retaining the first failure diagnostic. One otherwise identical noncolliding ordinary-module rename is the initial control. If the collision pair refuses before coexistence, test the original ordinary name alone to distinguish name admissibility from collision. Reuse the existing dual-platform and run/link harness patterns; add no stdlib dependency or broad platform matrix. This allocation authorizes the already-scoped fixture under Phase-5 reservations, not a naming correction or a static-only defect attribution. No source/build activity occurred during this allocation.

0931 QA evidence disposition (2026-09-10, bounded read-only): the existing dc78ddbe stocktake passes `adt::tests::polymorphic_constructors_are_slotless_templates` (Some/None), `traits::monomorphise::tests::rechecked_bare_constructor_value_mints_and_carries_its_concrete_instance`, its imported-caller-module twin, and `module::tests::concrete_to_template_conserves_and_never_reissues_prior_slot`. Current source gives Template no callable slot; these are existing behavioral companions to that construction boundary. They are not a freshly executed universal bootstrap sweep or numeric R17 ctor-partition measurement. No such current full-bootstrap/partition observation was located in this scoped review. Hand the retained NC-1 ctor-population / R17 evidence tail to the typecheck/backend owners for reconciliation using existing bootstrap-table and corpus/CLIF facilities; identify a current witness or source-backed supersession before claiming closure. Do not recreate old kind-specific machinery simply to preserve an obsolete test label.

MEASURE-C1/C2's historical before/after commission applies to the superseded separate-constructor-state/wrapper migration. That comparison is not current executing evidence. In particular, the passing imported-constructor unit locates the instance in the caller module, so the old premise that all such instances accumulate in `primitives` is not the current placement contract. Retire the old measurement design as superseded; make no unmeasured claim of net-zero code size or negative slot pressure. Any present cost/capacity claim needs its own comparable current corpus observation within the existing owning visit. 0931 stays open for the narrow ctor-population/partition evidence disposition, with no new source defect attributed and no new framework allocated.

0761 current disposition (2026-09-10): `tests/gen_ownership_flows.rs` already implements absolute balance on every measurement, in addition to value, differential, scaling and missing-measurement checks. Its five owning types and twelve positions cover let/borrowed temporary/return through 0–2 lets/curried capture/TCO/match contexts; there is no balance-exclusion switch. Existing dc78ddbe stocktake reports all five generated lanes and five capability/clean tests PASS. The clean measured case supplies the executing zero-residue control for these macro-free children; arithmetic plants check verdict/measurement plumbing, not a newly planted production defect. `SafetyMatrix` remains intentionally differential and is not credited as the exact lane. The focused 0763/0760 corpus supplies closure-owning shapes not enumerated as generator types, as reconciled by the 0766 rows.

The outstanding 0761 observation is the limited linked-runtime boundary: generated cases are `--run` only; 0763 A/B/C/C2 already execute run/link, while nested-data capture and closure-capturing-closure remain run-only in the inspected dedicated files. In the retained runtime/test visit, reuse one existing nested-data captured-closure program and the existing F closure-capturing-closure program under `link_then_run`, both ownership toggles with exact balance/value assertions; retain the already executing linked clean control. This samples the distinct nested-data and closure destructor paths without multiplying the full generated product across modes. Report combined generated+focused coverage honestly, not full linked Cartesian coverage. Filing remains open for that bounded evidence; no source/test change or new execution was performed for this disposition.

Q10 clause-specific disposition (2026-09-10): evidence is `/tmp/s122-q10-current-shapes-dc78ddbe.log`, HEAD `dc78ddbe` with the logged partial Q1 working-tree changes; there were no Q10 production changes. Do not label it a pristine unchanged-compiler rerun. Supplied-free curry pair passes 2/2, derive cases 5/5, function-valued `def` contract case 1/1. The first Display failure was an incorrect comma expectation; actual `Point(1 2)` matches the current builder, and the corrected oracle passes. It is not a compiler fix.

| Filing / face | QA classification and exact remaining owner work |
|---|---|
| 0815 derive panic/hang | Historical failure not reproduced by current three-constructor Ord and adjacent/field controls. Current public regression coverage is present. QA record may retire this failure claim; stdlib owner repairs `stdlib/derive/test.cl`'s obsolete blocked-shape ceiling/omission commentary in its retained visit. No helper/runtime correction is attributed. |
| 0815 macro-body location request | Current `spec/09-macros.md` §9.3 call-site convention and §9.14 item5 explicitly limit error spans; `src/expander.rs` uses the invocation span for runtime error wrapping. A richer body-location diagnostic would be an enhancement to that contract, not a reproduced defect. Do not add a guessed new requirement or failure test to close the old symptom. |
| 0835 structural embedding | No blanket closure from derive GREEN. Its own residual B3+2 and JIT-inline abort claims are separately resolved by current `tests/slist_sconcat_ownership_0835.rs` exact B3 and both teardown cases; all seven direct tests PASS in the existing stocktake. Source records attribute B3 to the removed glue cutoff and abort to the corrected match-release seam. Branch F already moved to 0888 and remains Q4/Q5. Runtime dev/design owners reconcile those exact clauses and the structural-embedding record; the typed-consume migration preserves this evidence and does not reimplement the old fix. |
| 0799 supplied-free curry | Historical sharp wrong-reject no longer reproduces: then-apply returns3; incompatible scalar-use control exposes the residual Fn. Current §4.6.3 already settles residual-free inference/ambiguity, so its historical semantic-fork paragraph is stale. Test/design(typecheck) owners reconcile the filing and `design/typecheck/auto-curry.md`'s observation-first stale-defect wording against this pair and existing guards; 0779's separately allocated drain unit is now closed by its recorded polarity evidence. Do not infer all historical matrix cells ran from these two observations or add a new matrix solely for old labels. |
| 0800 faces1/2 | Ordered definition-result behavior already has stocktake PASS in `def_definition_echo_lists_every_emitted_definition_in_order`; introspection describes the actual macro binding as specified. Int/stdlib record owners replace stale singular-result defect wording, preserving the existing observer. |
| 0800 face3 | Bare k evaluates to a closure; `(k 1 2)` invokes its specified zero-argument macro and rejects arity; equivalent local closure yields13. Nondefect under `spec/05-definitions.md` §5.7 and `spec/09-macros.md` §§9.5/9.10.2 plus current `stdlib/defs.cl`. Direct callable-def behavior remains a stdlib API/user choice, not an inferred compiler requirement or automatically closed enhancement request. |

Q1 overload-family reorder review condition (2026-09-10): `CallableArmId::from_ordinal` is generation-local, while `capture_affected_mono_demands` carries the old `InstanceLink.template` into a replacement. A preserved signature set may reorder clauses under §18.3, so old ordinal identity is not established correspondence to the new arm. This is a new Important correctness/dispatch condition, not a repeat of the plain same-type test and not authority for a particular API change. Binary/int owns the generation-transition correction design, with typecheck/types consultation only if the actual seam requires it.

The first proposed partially typed same-arity shape was invalid: its signatures overlap at Int/Int and registration correctly rejects it before redefinition. Test substituted fully concrete String/Int and Int/String clauses; that permanent pair passes 2/2 in `/tmp/s122-q1-overload-family-reorder-dc78ddbe.log` (run `766b0652-ac71-4876-9a8c-c28ba3903b1f`). It establishes concrete-family reorder coverage only: it does not create the generic captured-demand property and cannot classify the original finding as a nondefect.

QA's revised legal generic witness was executed using the already-built CLI in isolated temporary sessions, without builds or source/test edits. Initial `(defn f ([:a x] 7) ([:a x :b y] 42))`; define `(defn call-one [] (f 0))` and `(defn call-two [] (f 0 0))`; call both; replace with `(defn f ([:a x :b y] 42) ([:a x] 7))`; call both existing callers again. `/tmp/s122-q1-generic-arity-reorder-probe.log` preserves exact input/output: initial confirmations are genuinely generic `(Fn [a] primitives/Int)` and `(Fn [a b] primitives/Int)`, and initial callers return7/42. The first failure is replacement rejection: `cannot rematerialize prior instance 'user/f__arm1$Int+Int' ... same-language-type replacement declined the prior realization`. The process exits0 and old callers still return7/42, so exit/value assertions alone would miss the defect. A fresh session defining the already-reordered generic family accepts and returns7/42. Provenance is the existing working-tree binary at HEAD `dc78ddbe`, with current Q1/typecheck changes, not a pristine historical binary.

Source attribution is bounded to Binary/int's cross-generation demand replay. `crates/cranelisp-typecheck/src/program/register/multi_sig.rs::resolve_variant_types` preserves authored enumeration and rejects overlap only between equal arities; `register_mangled_variants` preserves that order. `resolve_one_overload_call` selects an `OverloadArm` by variant ordinal and derives a typed demand for the generic clause. `owned_overload_template` and `crates/cranelisp-typecheck/src/program/mono_collect.rs::instantiate_demand_roots` resolve that ordinal against the current declaration. `src/worker.rs::capture_affected_mono_demands` retains the prior demand unchanged, and `instantiate_captured_demands` replays it in the replacement world. The emitted prior-instance name corroborates that this subject reaches the captured generic-realization path. This demonstrates a wrong rejection under §18.3, not an observed wrong-body call or memory fault; no specific mapping API or repair is prescribed.

Test's single revised delta is a distinct permanent generic subject/control using that executed shape. The subject must require two complete f confirmations, both generic signatures in each family confirmation, no error/stale/dependent-recompilation report, and original named-caller results7/42 before and after reorder. The fresh reordered control requires one complete generic-family confirmation and7/42. Keep the passing concrete pair as its separate control surface. The permanent subject now supplies the intended RED before correction (record below). Binary/int design/dev owns the admitted family's cross-generation instance correspondence; scoped next review checks that condition, same-slot/ownership-ABI compatibility, no subset publication and existing-caller preservation. It does not repeat unrelated Q1/D1 gates or introduce a new language/API decision.

Permanent generic-family evidence (2026-09-10): `tests/repl_redefinition.rs::generic_overload_family_reorder_preserves_realized_named_callers` is intended RED and `generic_overload_family_already_reordered_fresh_session_control` PASS in run `61a51698-402e-453e-ab3b-fb8fa8f32aa4`, recorded in `/tmp/s122-q1-generic-overload-reorder-red-control-dc78ddbe.log` (1 failed, 1 passed, 28 skipped). QA inspected the permanent assertions and recorded output. Both generic signatures and prior realizations are established before rejection; the no-Error and second-complete-family requirements detect the otherwise false success of exit0 and surviving old7/42. This run reports `f__arm0$Int` as the first declined realization; the earlier probe reported `f__arm1$Int+Int`. Neither ordinal is an oracle or a distinct defect: both expose the same replacement-preparation rejection. The permanent RED/control is adequate for the assigned public condition. Correction and finding-scoped review remain pending with Binary/int; passing prior Q1/D1 evidence does not discharge this independent family correspondence condition. No broader allocation or additional execution was performed in this record update.

0779 completion evidence: source checks both `Deferrable` and `Final` over the same unresolved trait-declaration item, forbids publication of that unslotted declaration carrier, and distinguishes deferred retention from final AutoCurry resolution. `/tmp/s122-0779-polarity-plant-red-dc78ddbe.log` records intended deferred-count failure (0 versus1); `/tmp/s122-0779-polarity-restored-green-dc78ddbe.log` records restored1/1 PASS. Independent typecheck review reports no implementation defect. This satisfies the adopted candidate-(1) closure; it is not per-caller-seam behavioral proof, and the construction rationale for settled Final seams remains unchanged. The QA filing is deleted; evidence lives here and in PLAN.


## Approved uniform executable identity — coordinated evidence delta

The user approved the uniform identity and exact public API packet on 2026-09-10;
[canonical packet](../../design/arch/s122-overload-reorder-publication.md) owns
scope. Any remaining awaiting-approval prose in that carrier is a propagation
repair, not another user gate. QA read current types, typecheck, integration and
cache evidence homes at `dc78ddbe` plus S122 working-tree changes. This is GO for
the bounded coordinated types → typecheck → Binary/int migration, with backend
label/cache consumers visited only for actual dependencies. It is not completed
implementation or release evidence. Q3 remains a separate runtime condition.

| Owner / risk | Economical required observation and reuse |
|---|---|
| Types — full signature identity and collision resistance | Extend existing key tests in `crates/cranelisp-types/src/module/tests.rs`. One compact set compares direct `concrete_callable_key`, Binding-link, OverloadArm-link and MonoDemand projections for the same owner/full signature; selector ordinal and diagnostic site do not change executable identity. Require literal approved rendering, including nullary/nested Fn syntax. Distinguish legal `a → Int` versus `(a,a) → Int` at the same `[Int]` substitutions; ordered argument reversal; result-only Int/String nested Fn choices; same short nominal name in different modules and differing nested nominal arguments; different authored owners. Reuse current nominal/home tests rather than adding a product matrix. Alpha-renamed scheme variables, repeated occurrences and unused quantified variables must project identically using the approved first-occurrence ordering. One higher-kinded-head substitution observation covers the explicitly reused `apply` behavior. |
| Types — error and installed-state authority | Focused cases for argument-count mismatch, residual nonconcrete signature, non-function signature and unsupported template must return the specified error variant, never an old-key fallback. Adapt `install_instance_derives_key_preserves_backlink_and_mints_slot` and `mismatched_instance_candidate_is_rejected_before_mutation`; require helper/install agreement from actual settled signature, preserved backlink/slot, and refusal of mismatched stored key/payload without table mutation. Reuse restored-state validation coverage with one mismatched persisted instance key; helper success alone is not installed/restored-state proof. |
| Typecheck — authoritative generation/schema and complete demand | Adapt `program/mono_collect/tests/result_context.rs` existing result-only closure, nested/container, selected-overload and imported-hop observers to the new context API. Assert actual installed signatures, distinct keys and caller references; expected identity must include an independently written full-signature/rendering expectation, not just call the helper twice. Add or extend one existing multi-sig unit with legal repeated-variable different-arity arms to prove two installed instances cannot collide despite equal substitution vectors. Preserve existing overlapping-signature rejection; do not turn invalid same-arity generic fixtures into acceptance tasks. |
| Binary/int — selector remap and atomic same-key replacement | Keep the permanent generic reorder intended RED/control unchanged as the public acceptance anchor. A focused original-preparation unit observes old arm → uniquely matched staged scheme before replay, unchanged concrete keys/slots for both realized signatures, updated backlinks to the staged selectors, and unchanged named caller references. Use alpha-renamed/reordered template schemes in this module observation to cover the packet's existing signature comparand; keep a constrained-scheme identity/rejection control at that same comparand if not already covered. Compile/publish through the ordinary path and observe current callable targets plus required prior-owner retention, not only successful key construction. Reuse complete-family rejection, same-type ownership-ABI refusal, changed-language-type fresh-slot/old retirement, unrelated local helper and original Q1/D1 rollback cases. Failed correspondence/derivation must leave the whole prior family, instances, slots/GOT and owners intact; never publish only a matched subset or recompile ordinary callers. |
| Backend + test — table/native/cache agreement | Reuse `tests/cache.rs::cache_result_only_returned_closure_specializations_agree_uncached_cold_and_warm` with its actual warm cache-hit assertion. Select existing ordinary, concrete overload and generic/self-call acceptance fixtures for JIT and object/link execution; record the named subset at handoff, adapting a fixture only if an actual label-consumer path is otherwise unobserved. Include one recursion/self-call subject that uses a generic instance key and an existing concrete-overload control; value/termination plus real object/cache load must agree. No wholesale native-label rename or three-class × mode matrix is allocated. |
| Backend + test — semantic cache retirement | Bump the approved coherent semantic cache version and its frozen assertion. Reuse the cache-version rejection harness: a prior-version sidecar/object pair with otherwise current compiler fingerprint must be refused for version mismatch, then rebuild/current warm reuse must work. Observe refusal before stale object/key installation; changing only the build fingerprint cannot satisfy this condition. One stale/current control pair suffices; no old binary farm or serialization-shape expansion. |

Deliberate arming stays proportional. The existing permanent generic reorder
RED already detects the ordinal-replay defect and must turn GREEN after the
migration. Types dev performs one temporary result-omission key mutation against
the result-only distinction observer, records its intended collision failure,
restores production and records GREEN. The explicit malformed-key install and
old-version cache cases are direct negative controls, not reasons for another
mutation per row. Reuse D1's already demonstrated compensation-removal RED and
restored GREEN; rerun the affected D1 case after migration without planting the
same fault again unless that compensation mechanism changes.

Retained reservations permit the approved producer-before-consumer compile gap;
no owner claims completed handoff from an uncompilable partial migration. Types
hands off the exact approved signatures, derivation/error evidence and install
validation; typecheck hands off grounded full-signature keys and keyed references;
Binary/int integrates generation correspondence and transaction observations;
backend resolves only dependent label/cache concerns. Test owns the preserved
public reorder pair and existing public/cache/link subset. Root coordinates
exclusive source/build ownership. Any new public delta beyond the exact packet
returns to its existing gate, not an inferred extension of this allocation.

Completion requires the focused module/public results above, finding-scoped
review of identity authority and generation/cache boundaries, then the existing
full-suite gate after the chain compiles coherently. Exact generated API changes
must match the approved two method replacements, function/error additions and
stated trait implementations; later generated-diff confirmation remains required
and separate from ACT0955 formatting contraction. Preserve original Q1/D1
acceptance and the explicit absence of public codegen-failure reachability proof.
No new tests, source implementation or builds were performed for this delta.

## Identity migration executing checkpoint

QA records the following owner execution evidence on 2026-09-10 against HEAD
`dc78ddbe` plus the evolving S122 working tree; it is not a pristine-checkpoint
rerun or a QA build. Current reservations/status are in
[SPRINT.md](../../sprints/archive/sprint-122.md).

| Surface | Available evidence and bounded credit |
|---|---|
| Types uniform key producer | 283/283 PASS, run `8b8cd4cd-fdbc-4eae-b349-4748f0dec942`, `/tmp/s122-types-signature-key-nextest.log`. Existing `/tmp/s122-types-key-result-omission-red.log` records intended distinct-result collision failure in `executable_key_result_context_and_nominal_structure_are_lossless`; restored production is covered by the green types run. Independent review reports no findings for that delivered producer. |
| Typecheck context-bearing consumers | Full crate903/903 PASS, run `bc3f7d54-f41a-4d87-8910-92f8eaf717dd`, after repair of48 obsolete key-spelling test expectations. The remaining canonical negative assertion was separately corrected and passes1/1 in run `2b772a0a-a7a5-4111-aba6-5b9978408548`; root readback is complete. This is the reported producer/consumer completion, not an assertion that old-key expectation failures were48 production defects. |
| Binary/int integration | Combined18/18 PASS in `/tmp/s122-int-signature-key-focused-green-dc78ddbe.log`, including the original permanent generic reorder subject/control and original Q1/D1 transaction checks; agent compilation also passes. Later removed-arm correction/control batch8/8 passes and finding-scoped review is closed. Credit same-family generic reorder as corrected in that integrated batch; preserve its original RED provenance. |
| Remaining cross-class publication condition | A distinct permanent overload→ordinary regression remains RED at the types publication gate. Arch owns its private correction under existing REPL §18.1/§18.3; no new API or new QA test allocation is inferred. Its correction/evidence remains outstanding despite the above green batches. |
| Backend/cache and overall acceptance | Key/native-label, self-call/object/cache agreement and semantic cache invalidation observations remain pending. No overall identity-migration adequacy or sprint acceptance is claimed. Retain existing scoped review, generated API confirmation and fresh full-suite gates after coherent completion. |

D1 evidence is private, armed compilation/compensation and production diagnostic
attribution, not a public failure-trigger test. The deliberate compensation
removal produced its intended fresh-cell RED in
`/tmp/s122-d1-compensation-plant-red-dc78ddbe.log`; restored production passes in
`/tmp/s122-d1-compensation-restored-green-dc78ddbe.log`, and the later integrated
18/18 includes the D1 witness. This supersedes earlier pending compensation
wording in the chronological observations. PLAN now names the live private unit
and successful public sequential-turn controls instead of removed failed-codegen
cases. No legitimate public source-triggered backend failure is established;
none is requested to replace the approved private evidence.

## RP4 cached executable reconstruction intake

Current public evidence is `/tmp/s122-public-identity-cache-link-evidence-dc78ddbe.log`
(2026-09-10, HEAD `dc78ddbe` plus S122 working tree, production frozen during
test's reservation). Existing unchanged
`tests/multi_arity_clause_param_51_2.rs::rp4_unannotated_backflow_accepted_and_runs`
is the sufficient small repro: two unannotated clauses, the two-argument clause
calling its three-argument sibling, then `main` invokes `(rp4 3 4)`. Run
`08c3de7a-2009-4c3d-b980-cb7b111b4785` observes3 in fresh REPL/run/link and cached
REPL; cached run/link exit1 at rematerialization rejection. The diagnostic's1
is process failure, not a wrong language result. No native wrong-body execution
or memory fault is observed. Existing fresh/cached mode controls discriminate
the condition; no new matrix or smaller speculative fixture is required.

QA source reading localizes the rejection to
`src/worker.rs::plan_demand_publication`: its expected staged key plus
`Life::Concrete`/matching `minted_from` observation is absent. The emitting
condition does not itself identify why replay missed. A bounded source lead is
that `capture_mono_demands` captures concrete `minted_from` provenance, while
`crates/cranelisp-typecheck/src/program/mono_collect.rs::instantiate_demand_roots`
requires the selected current arm to be `Life::Template`. RP4's documented
back-flow settles its parameter types concrete. This is a hypothesis about the
producer/consumer lifecycle boundary, not proof that the fixture took that exact
branch or authority to skip a required realization.

Next owned investigation belongs to retained Binary/int entry preparation. For
the exact rejected two-argument key, compare cached prior binding/key/link and
prior/staged selected arm Life/scheme; capture replay warning/result and staged
key/link lookup, paired with the existing fresh source control. One original
preparation/module observer is sufficient if private instrumentation is needed
under that owner's later reservation. It must distinguish whether historical
provenance from an already concrete arm is being treated as a reusable generic
template demand, versus missing/misrestored producer state. Consult typecheck
only if the observed producer lifecycle is wrong, or backend only if the actual
restored metadata differs from what was written. Do not infer an object-label
fix, weaken rejection, drop provenance, or assign source correction from the
error text alone. Preserve all six existing outcomes as acceptance of any
attributed correction.

Other allocated observations now execute: ordinary all-mode control PASS
(`4be1039e-a366-4d8f-afea-a6eaf492025c`), final generic reorder2/2 PASS
(`99481035-058d-43e5-baba-c3253129bcb4`), and cache identity3/3 PASS
(`a7eb9cc5-4fa1-446e-b646-604f3564bb77`). The latter covers result-only closure
uncached/cold/actual warm agreement, generic self-call JIT/warm-object/link, and
prior schema28 rejection with current fingerprint, paired object rebuild and
current warm reuse. The initial schema fixture lacked an object and was repaired
to an existing object-producing fixture; that was a test setup failure, not a
compiler defect. Root reports types285/typecheck903/backend583 passing and their
identity reviews closed. These are credited bounded results, not overall
adequacy: RP4 cached executable reconstruction remains an open current defect.
No production/test edits, builds or extra execution were performed by QA here.

## Uniform identity slice — final bounded adequacy

QA judges the allocated uniform identity evidence **adequate for generated API
baseline confirmation** on 2026-09-10. This supersedes the open identity/RP4/cache
statuses in the chronological checkpoints above. It is not overall S122 or
Phase-5 acceptance: Q3/runtime, evals, shared document checker and the remaining
sprint closure gates stay open. No new broad review/test cycle is required by
this assessment.

| Completed boundary | Final evidence / finding disposition |
|---|---|
| Types key authority and cross-class publication | 285/285 PASS, `/tmp/s122-types-cross-class-green-dc78ddbe.log`, run `c6acbdfd` (prefix). Approved API and private overload↔ordinary publication correction independently reviewed without findings. Existing result-omission intended RED and restored-green evidence establish collision detection. |
| Typecheck consumers | 903/903 PASS, `/tmp/s122-typecheck-signature-oracles-green-dc78ddbe.log`, run `bc3f7d54-f41a-4d87-8910-92f8eaf717dd`; residual canonical negative corrected1/1 in run `2b772a0a-a7a5-4111-aba6-5b9978408548`, root verified. Identity review closed. |
| Backend consumers | 583/583 PASS, `/tmp/s122-backend-signature-key-full-green-dc78ddbe.log`, run `795667b5` (prefix); identity review closed without findings. Public object/cache evidence below closes the separate execution gap. |
| Binary/int generation/transaction | Existing18/18 plus agent compile and removed-arm8/8 remain credited; the removed-arm review finding is closed. Generic reorder public subject/control remain unchanged and pass2/2, run `99481035-058d-43e5-baba-c3253129bcb4`. Existing ordinary all-mode control passes, run `4be1039e-a366-4d8f-afea-a6eaf492025c`. |
| RP4 cached reconstruction | The unchanged six-mode public RP4 witness passes, `/tmp/s122-rp4-public-green-dc78ddbe.log`, run `9d5b51ba-f957-444a-bcc8-60e3d1253278`. Worker7/7 PASS, `/tmp/s122-rp4-worker-focused-green-dc78ddbe.log`, run `8799b247` (prefix), includes the back-flow concrete-arm preparation and existing D1/reorder controls. Use this7/7 log, not the misleading standalone filename containing an intermediate failure. No production review findings remain; the source comment now correctly records follow-on ownership completion and root verified it. |
| Real object reuse and cache retirement | Final3/3 PASS, `/tmp/s122-public-cache-object-review-correction-dc78ddbe.log`, run `e8b05c34-130f-4131-8dfb-6fbbd8aa9d40`. The original generic-only util fixture was deliberately armed and failed because util.o was absent, run `fb45ef08-e7c5-4baa-bde9-bf5dba3b8fdc`. A concrete exported wrapper causes the retained generic recursion to be emitted in util.o; cold/warm/link return5 and exact object bytes/mtime remain unchanged across warm/link. Result-only closure metadata reuse remains separately credited. Current-fingerprint schema28 refusal, object rebuild/schema29 restamp and subsequent warm reuse pass. The object-cache review finding is closed. |

The final cache correction supersedes the earlier claim that a generic-only
module metadata hit proved object reuse. The missing-object RED and unchanged
object GREEN make the final observer discriminating. Likewise, final RP4 public
and worker results supersede the earlier reconstruction intake without erasing
its failure provenance. No remaining identity finding is carried as hidden
follow-up work. The runtime Q3 classification is unaffected.

Arch regenerated all seven API baselines. QA read
`/tmp/s122-identity-public-api.diff`: types has exactly20 added and2 removed
lines for the approved context-bearing method replacements, shared helper and
non-exhaustive error surface (including generated standard/auto-trait entries).
Arch reports the other six baselines byte-identical; ACT0955 contraction is
untouched. This is the concrete generated delta ready for the existing user
confirmation, not QA approval to widen the API or contract other baselines.
Canonical Binary/int/typecheck design alignment and finding-scoped reviews are
reported complete. QA performed record/log/diff inspection only; no production
edits, compiler builds or fresh executing tests were performed here.

## Readiness and closure

This assessment reuses the existing stocktake and source observations; it creates no new executing compiler evidence. Design readiness is assessed per stream. D2/D4/D5 are ready for bounded Phase-5 reproduction/attribution, with an explicit stop before any ungrounded correction; they do not authorize guessed fix designs or test authoring in Phase 3. D1 private compile/publish failure evidence substitution was approved on 2026-09-10; implementation and executing evidence remain pending, with public success controls retained and no claim of public codegen-failure reachability. D3 producer and all selected consumer designs are reviewed and adequate. D8, the exact limited private construction/traversal/transfer amendment, was approved on 2026-09-10; arch, intrinsics/shared and primitives contract propagation is complete; source implementation and executing evidence remain pending under their allocated owners and later phase gates. D6 gates live execution, not Phase-5 harness authoring; D7 shared-pilot scope is approved; its implementation and evidence proceed under authorized Phase-5 reservations. Phase 4 organization was authorized on 2026-09-10; the S122 execution wave plan (Git history) sequences the following evidence boundaries, with Phase 5 authorized on 2026-09-10 and implementation assigned through sprint reservations; live execution still requires D6. The approved METHOD producer→consumer continuation permits temporary compile failures within retained reservations; it is not a completed handoff and closes only with the allocated behavioral and full-suite evidence.

| Stream | Current readiness boundary |
|---|---|
| Eval runner/corpus/grader | Local stub harness (E1, maintenance check) delivered and adequate once test's attribution/empty-log correction lands; run `self-check` when the runner or fixtures change and before a live baseline, outside the default suite. E2 (diagnostic observer) has one live observation: `claude-haiku-4-5-20251001`, one attempt per task, both tasks complete success including reviewed sequence-io API compliance; four earlier attempts were pre-inference provider rejections. This is a smoke observation, not a reliability estimate; tokens and cost are unknown. The enabling request-cap correction in `src/agent/provider.rs` is established only by that live acceptance: its module unit is unexecuted because the agent-feature lib tests do not compile, which is open sprint intake for dev. Raw reports and QA assessments are retained locally under `.local/s122-agent-evals/haiku-baseline-20260919*/`. |
| Generic/IO and language/collision intake | Ready for bounded existing-witness reduction and attribution; stop before a correction without its owning design and intended RED. |
| Failed-turn replacement evidence | GO at the design-readiness boundary: D1 substitution approved on 2026-09-10. Implementation and executing evidence remain pending under Phase-5 reservations and subsequent closure gates; retain public success controls and the explicit absence of public codegen-failure reachability proof. |
| Macro/runtime transfer | Binary/int and intrinsics designs reviewed: normal success discharge, explicit trap forfeiture, nine consuming APIs and typed callbacks align. Intrinsics Q11 now specifies admission to Pending, successful-send publication, loser cancellation before ready-receiver repoll, exact once disposal, winner control and unwind-safe scoped barrier cleanup. The dependent launch fixture belongs to retained backend dev. Primitives design is reviewed against its complete declaration projection and exact construction/traversal/transfer mapping. GO at the design-readiness boundary: D8 was approved on 2026-09-10. Shared guard/contract design propagation is complete; source implementation and executing evidence remain pending under Phase-5 reservations and subsequent closure gates. D0 clause-convention observations precede host transfer; integrated evidence remains the completion gate. |
| Reload/result/convergence | Binary/int design reviewed against Q6–Q9: explicit demand staging into the same publisher, private replay retirement and canonical helper consumption align. Backend design also reviewed: canonical result-root call-site artifact observation, both Vec guard CFG polarities and scoped CLIF reconciliation are adequate. GO for these selected mechanisms; 0779 uses its existing typecheck design and dev-owned private unit. Attribution-driven behavior changes retain their separate stop. |
| Shared document-checking pilot | GO at the Phase-3 design/evidence-allocation boundary: D7 and host/adapter choices are approved, the shared checker contract and bounded evidence allocation are reviewed. Shared mechanism/project declaration work, read-only validation in both repositories, Cranelisp adoption and repairs remain pending under Phase-5 reservations and subsequent closure gates. Magic edits/upstream publication need subsequent approval; no blanket residual baseline migration. |
| Record retirements and baseline formatting | Ready for source/evidence reconciliation within owning streams; generated API contraction still returns for user confirmation. |

The reviewed design carriers are [Binary/int](../../design/int/s122-closure.md), [intrinsics](../../design/intrinsics/ownership-and-disposal.md), [primitives](../../design/primitives/primitives.md#24-typed-abi-boundary), [backend](../../design/backend/s122-closure.md), and the existing [auto-curry evidence design](../../design/typecheck/auto-curry.md). D1 and D8 are approved with implementation and executing evidence pending. D7 shared document-checking pilot scope, host ownership and checked-in adapter choices are approved; the shared checker design and evidence allocation are adequate. Phase 4 was authorized on 2026-09-10; Phase 5 was authorized on 2026-09-10, and subsequent Magic edits/upstream publication remain separately gated. D6 is a future live-evaluation configuration/budget gate and does not block runner design or implementation planning. No additional compiler contract decision is inferred from owner/copilot execution policy.

At stream closure, inspect the actual change, dev unit evidence, independent test evidence, review findings and exact API confirmation. At composition closure, run the fresh default suite and isolated agent lane in their required environments, then the authorized live eval baseline. Report known/environment/provider limits separately. Broaden testing only for a changed condition or unresolved composition risk. Update PLAN/spec traceability once actual evidence establishes coverage; this assessment does not confer Tested status.


## Generated identity baseline confirmation and runtime handoff

The user's subsequent explicit approval on 2026-09-10 confirms the generated
identity baseline: types +20/−2, other six unchanged, ACT0955 untouched. The
confirmation checkpoint described above is closed; it is not whole Phase-5
acceptance. No further identity-baseline permission is pending.

The next reserved test work is the existing Q4/Q5 macro before-state and Q6
`/mem` evidence, not another readiness cycle. Reusable exact artifacts are
`tests/macro_turn_marshal_leak_0889.rs`'s nullary and one-argument marginal
programs, existing interior-alias cases, and
`tests/repl_introspection.rs::mem_with_expr_emits_signed_delta_line` with its
`str-concat` heap result and rendered `"hi world"` check. The /mem case currently
checks signed-field presence, not result-release balance; use the already
allocated warmed heap/control refinement to establish the before-state.

For Q5, `tests/plan/s118-test-plan.md` §2.5 preserves the P4 historical setup:
fresh isolated session, debug binary, `--run --no-cache`,
`CRANELISP_RC_STATS=1`, full `CRANELISP_LIB=stdlib/` and trivial Int-returning
child. It is a setup/provenance lead, not a current golden or authoritative old
mechanism claim. Record the exact chosen input/library/configuration and current
counts before the grouped runtime migration, then repeat that identical setup
afterwards. No retained exact historical raw session was established by this
bounded readback; do not invent one or assert1143. Reuse the minimal current
macro marginal witnesses for slope and the one paired session measurement for
fixed overhead; do not rebuild the historical P-ladder or add a matrix.


## Q4/Q5/Q6 allocated before-state recorded

QA read `/tmp/s122-q4-q6-before-red-dc78ddbe.log`,
`/tmp/s122-q5-full-stdlib-before-dc78ddbe.log` and the exact two test diffs on
2026-09-10. These are test-owned executions against HEAD `dc78ddbe` plus the
recorded S122 working tree, not a QA rerun or a pristine historical binary.
The before-state adequately arms the existing allocation; implementation is
already authorized. No additional readiness gate or matrix is introduced.

| Allocation | Exact before-state and continuing obligation |
|---|---|
| Q4 macro discharge | Historical magnitude oracles first pass2/2 (`06be9166-8af8-4b8b-9fb2-b4259525f673`). Renamed permanent `tests/macro_turn_marshal_leak_0889.rs::{macro_turn_marshal_one_argument_expansion_is_balanced,macro_turn_marshal_nullary_expansion_is_balanced}` require balance and both fail as intended (`0ad9accd-129e-4cba-bf11-15d604b46ab2`). Each control allocates/frees1; one-argument subject3/1 gives marginal+2, nullary subject2/1 gives marginal+1; child exits0. Same minimal programs/configuration, changed acceptance oracle, not a production regression. Existing interior-alias run/link/assert/quarantine guards pass4/4 (`3bd8a1cb-2cf0-461f-b4ee-c5baea0cd045`); the REPL case was not in that filter, so do not report5/5. Retain these balance and alias observations after grouped migration alongside allocated module ABI/transfer/trap evidence. |
| Q6 memory observation | `tests/repl_introspection.rs::mem_with_expr_emits_signed_delta_line` retains its name and now warms `str-concat`, checks scalar `/mem 0`, then separately checks rendered heap `"hi world"` and heap delta. Prior field-only case passed1/1; strengthened case fails as intended (`a956c445-7255-46cd-b5d2-d3c7b264e278`). Scalar alloc/dealloc/bytes/live deltas are0; heap alloc+3/dealloc+2/bytes+32/live+1. This arms post-owner-release sampling, not a bootstrap/macro residue inference. Correct rendered value and balanced live delta remain separate acceptance observations. |
| Q5 original session | Exact isolated input is `(import [primitives [Pure]])` then `(defn main [] (Pure 0))`, retained at `/tmp/s122-q5-before.jHUHi6/user.cl`. Run with cleared environment, `CRANELISP_LIB=/home/alilee/cranelisp/stdlib`, `CRANELISP_RC_STATS=1`, debug binary and `--run user.cl --no-cache`; exit0. Current alloc1198/dealloc55 gives1143. The log retains input/binary hashes, clean library tree `f51a1bcdbe933e68d2ae86a52dea4984d4c59ef2` and exact command. Reuse that input/library/configuration/build mode/cache posture for the paired after observation;1143 is a measured current before-state, never a threshold or claimed necessary after value. Report fixed-session change separately from Q4 marginal balance. |

The original raw-session availability limit in the earlier handoff concerned
S118 provenance; a reproducible current Q5 session is now available at the
explicit path above. A bounded search found no old long Q4 function-name
references in current `tests/plan`, design, spec or sprint Markdown; QA uses the
new live names above. ACT0956's inherited owner is corrected to intrinsics dev
as already allocated by Q11. No new source, test or build work was performed
for this record update, and there is no material evidence concern requiring
interruption of the authorized runtime implementation.


## Intrinsics producer, Q3 module and Q11 evidence checkpoint

QA inspected the current module cases and owner logs on 2026-09-10 without
source/build activity. Focused8/8 PASS is recorded in
`/tmp/s122-intrinsics-handle-q3-q11-final-green-dc78ddbe.log`, run
`c302a849-f90c-4654-8b2c-6b7e16ae5d11`. It covers consumed-owner balance, debug
leak detection, unrelated-unwind handling, shared/unique returned Bind cases,
ready-loser/winner handoff and the current trusted-base guard. It does not prove
integrated public Q3 sequence behavior or macro consuming ABI/discharge.

Full intrinsics run `f9a7fbea` (prefix),
`/tmp/s122-intrinsics-full-sandbox-result-dc78ddbe.log`, reports346/349 PASS and
three socket/reactor timeouts. The three named reactor cases then pass3/3 in
the authorized environment, run `88059622-c822-4350-89c6-927605ad3ead`,
`/tmp/s122-intrinsics-reactor-authorized-green-dc78ddbe.log`. Record this split
environment evidence honestly, not a single full349-green run.

The handle-bomb plant disables expected leak detection and fails because no
expected panic occurs; the unwind plant produces the intended destructor
double-panic/SIGABRT. Exact logs are
`/tmp/s122-intrinsics-handle-bomb-plant-red-dc78ddbe.log` and
`/tmp/s122-intrinsics-handle-unwind-plant-red-dc78ddbe.log`; restored behavior is
covered by focused8/8. The trusted-base plant in
`/tmp/s122-intrinsics-trusted-base-plant-red-dc78ddbe.log` detects an added
immediate-file call changing a per-file count. Independent review found that
this guard still permits an unauthorized caller substituted at the same count
and misses nested-module sites. That Important coverage finding remains open
for the queued exact guard correction and one scoped re-review; do not credit
the plant as proving a recursive function-level allow-list. Current production
sites and Q3/Q11 have no review findings. Public API baseline generation and
confirmation remain with arch's existing gate.

**Q11 / ACT0956 evidence is complete at its allocated module boundary.**
`crates/cranelisp-intrinsics/src/io/tests.rs` contains
`ready_blocking_loser_disposes_successfully_published_result_once` and
`ready_blocking_winner_transfers_result_to_caller`. Each admits the branch to
Pending before releasing the worker. The test-only barrier in `io.rs` fires
only after successful oneshot publication. The loser drops its still-unpolled
ready receiver and the nonzero disposer observes exactly83 once; the winner
polls the same ready handoff, observes no disposal before ownership transfer,
and its caller disposes exactly89 once. The scoped barrier releases on unwind
and normal execution waits for the worker handoff to finish. This directly
satisfies ACT0956's deterministic ready-state, exact-value/once and winner
criteria; no additional public test or runtime mechanism is required. Root subsequently verified the source and resolved/deleted ACT0956; the durable
[closure record](../../sprints/archive/sprint-122.md#select-ready-loser-evidence-closure)
retains its disposition independently of the unrelated guard finding.

Q3's shared-parent module RED now turns GREEN with its unique control and final
balance assertion. Retain the already allocated public reduction/aggregate
acceptance after grouped consumer migration; neither that public result nor
Q4/Q5 macro discharge is claimed by the producer's focused run. No new matrix
or readiness gate is introduced.


## Standing-category reconciliation for filing0944

QA read the original referred coverage-gap/negative-coverage artifacts and
current PLAN before disposition. Those two dated artifacts do not themselves
define the category, and the historical QA command path is retired. However,
PLAN already explicitly names the standing definition-variants lens and contains
variant/positive/negative matrices; the filing's universal absence claim is
false. Its remaining discoverability/currency concern is repaired by
[PLAN's standing audit section](PLAN.md#standing-coverage-audit--definition-variants),
which states the existing procedure, current scoped family status and limits
of historical matrices under current QA risk/cost rules. No complete fresh
variant census, new test matrix or implementation convergence is claimed.
The QA-targeted0944 filing is resolved/deleted; the linked PLAN section is the
durable closure carrier for the original sprint inventory row. No source/tests,
builds, shared skill or policy changes were made.


## Primitives evidence and guard review checkpoint

Primitives focused11/11 PASS is recorded in
`/tmp/s122-primitives-d8-focused-green-dc78ddbe.log`, run
`8e1f35eb-d874-4dbc-84fb-b9995a1dde72`; full102/102 PASS is recorded in
`/tmp/s122-primitives-full-green-dc78ddbe.log`. Credit the existing declaration
ABI/negative checks, parse controls, owned string/Vec handoff, identity borrowing
and quote/shared-tail balance observations at their module boundary. Independent
review reports no current production conversion/transfer defect, but final
acceptance is not established by these green runs.

Three deliberate prohibited-site plants each produce their intended exact-site
guard RED: `/tmp/s122-primitives-adoption-guard-plant-red-dc78ddbe.log` adds fresh
adoption in `_force_alloc_dep`;
`/tmp/s122-primitives-borrow-guard-plant-red-dc78ddbe.log` adds borrowing in
`make_sexp_sym`; `/tmp/s122-primitives-storage-guard-plant-red-dc78ddbe.log` adds
raw transfer in `_force_alloc_dep`. Restored production passes the focused and
full sets. These prove detection of those directly spelled prohibited sites,
not every equivalent call spelling. Review found crate-visible
`AbiHandle::{from_abi,into_abi}` admits out-of-wrapper trait-dispatch conversions
that the guard does not count. That blocking guard finding remains open for
the queued distinct primitives correction and one scoped re-review; it is not
covered by the three plants or waived by current production correctness.

The separate intrinsics guard finding is now closed by scoped re-review. Its
recursive exact enclosing-function/site inventory detects the same-count
unauthorized-helper move in
`/tmp/s122-intrinsics-handle-guard-same-count-move-red-dc78ddbe.log`, run
`f328523a` (prefix); restored1/1 PASS is in
`/tmp/s122-intrinsics-handle-guard-green-dc78ddbe.log`, run `e0a1f21b` (prefix).
This supersedes the earlier open immediate-file/count-only condition. Retain
its lexical-analysis limitation: this is the delivered source-site guard, not
a general semantic proof over arbitrary Rust spellings.

Public consumer integration and generated runtime API baseline confirmation
remain pending. Q11's separately closed action remains closed; no public Q3 or
macro closure is inferred. QA inspected logs and updated owned records only;
no new allocation, matrix, source edit, build or execution was performed.


## Primitives guard closure and backend runtime consumer checkpoint

The primitives trait-dispatch guard finding is **closed** after the one scoped
independent re-review. The out-of-wrapper trait-call plant in
`/tmp/s122-primitives-abi-trait-guard-plant-red-dc78ddbe.log` fails as intended
on forbidden `bool.rs`; restored1/1 PASS is recorded in
`/tmp/s122-primitives-abi-trait-guard-restored-green-dc78ddbe.log`, run
`b89e61a5` (prefix). The corrected guard covers qualified, UFCS and method
conversion calls, restricts `AbiHandle` use to approved files, and pins the
approved wrapper/helper sites. Preserve its lexical boundary; do not represent
it as semantic analysis of arbitrary equivalent Rust. This supersedes the
blocking status in the preceding historical checkpoint, without changing the
credit for the earlier three direct-site plants or the focused11/full102 runs.

Backend runtime-consumer review reports no material findings. Focused4/4 PASS
(run `4dbc0fbe`, prefix) and full586/586 PASS (run `cb4a87e5`, prefix) are
distinct from the earlier identity-only583 run. Compile/format checks pass;
clippy's recorded existing lint debt is not a clean-clippy result. Actual
solution-golden/public integration remains unexecuted pending the host build;
backend module success does not substitute for it. Intrinsics design/crosspair
records now reflect the closed guard and delivered primitives/backend consumers.

Binary/int host completion, public integration and exact generated runtime API
baseline confirmation remain pending under their existing allocations. No
additional gate, matrix, source change or compiler execution was introduced
by this records-only QA update.


## Q4 remaining alias residual after host migration

Host module52/52 PASS (`82cbd387-292a-4778-9826-5ecf3decac28`,
`/tmp/s122-int-runtime-module-focused-result-dc78ddbe.log`) does not close the
public macro discharge condition. Existing permanent pair run
`8054f1da-10b2-4cc0-8ff6-1c2ff51e98ef` is1 PASS/1 FAIL: nullary expansion
balances; one-argument alias retains marginal1 against control0. This improves
the earlier+2 but remains an acceptance failure, not a new permitted residual.

QA read `/tmp/s122-int-d0-clif-result-dc78ddbe.log` and current source without
builds. The successful identity-clause path increments the extracted returned
child once in its match block (`v8`) and again at the return join (`v2`), then
calls the argument-list consumer on `v1`. The constructor-result/nullary paths
do not have the same two-retain pattern. Current `src/expander.rs::invoke_clause`
transfers its argument and copies/consumes the successful returned owner once;
`src/process_form/macro_clause.rs::pin_macro_clause_ownership` clears the
summary as required. These observations support investigating generated alias
lowering, not declaring host modules sufficient or changing the consuming ABI.

The bounded next owner is backend: observe the exact prepared MacroClause
scheme, bound parameter type and ownership/provenance decisions responsible
for both emitted retain sites, using this existing identity clause and the
existing nonalias/nullary control.
At that checkpoint, the now-retired `defn_param_types` helper in
`crates/cranelisp-backend/src/compiler/fn_compiler.rs` queried `Binding::callable` by generated definition name, whereas the macro
body lives under its selected clause; this is a specific lookup lead, not proof
that a missing type causes the residual.
`crates/cranelisp-backend/src/compiler/match_codegen.rs` has a borrowed-return
upgrade and the function compiler also protects escaping values. Determine
whether the observed pair is duplicate protection or requires a balancing
release before prescribing a correction. One module/CLIF observation at that
seam under the backend reservation is sufficient; preserve the existing public
RED and avoid another matrix or guessed release. Binary/int retains its own
reservation and does not acquire backend source ownership through this record.
No new public test or source/build work was performed by QA.


## 0932/0936 current realization-roster evidence handoff

QA read both live filings, `design/arch/total-concreteness.md` §3.3, the
S119 NC-R row, current lifecycle and actual bootstrap source. The authoritative
ruling retains an executing closed production uniform-body roster observation
to expose an undeclared additional representation dependency. That obligation
is not discharged by synthetic `UniformRust` fixtures or a designer's witness
assertion. The historical four-member set and I-ABI rationale are superseded;
0932's vec-len inline/no-slot/no-shim obligation is already satisfied.

Source at this record's date required a narrower, accurate projection:
bootstrap mounted `catch-runtime-error` through `insert_primitive`, and a
bootstrap unit test checked a polymorphic `Life::HostPromised` with no slot.
S123 W1 removed the primitive and that test. `TemplateBody::UniformRust` is a supported
recipe, but its presence in a synthetic typecheck fixture is not a production
roster. A UniformRust-only empty census would miss the actual hand-written
polymorphic body and falsely discharge the contract. No new lifecycle or API
requirement is inferred from this mismatch.

One settled next handoff: in the later test reservation, coordinate the existing
root/bootstrap module owner to reuse `fresh_tables` and real
`mount_synthetic_modules`, then enumerate the actual mounted polymorphic
hand-written realization entries through current HostPromised/UniformRust
carriers. Establish the exact canonical owner/body set from that production
mount before fixing an oracle; include neither source/synth templates nor
inline operations merely because their scheme is generic. Pair the enumeration
with the existing catch-runtime-error no-slot/scheme observation and existing
Vec inline guards; record each real roster member's existing representation
dependencies. An explicit unexpected-member negative over that same projection
can demonstrate the closed-set refusal without new runtime machinery or a
public-mode matrix. The cell and plan must say backend uniform-realization
roster, not polymorphic typecheck licence. Existing tests alone do not establish
this closed production set, so0936 and0932's linked second deliverable remain
open for that one evidence task. Design/primitives should remove the unsupported
claim that a production UniformRust roster is already pinned; root has this
source-backed handoff.

## Public Q3 reduction and Q6 follow-through

The existing Q3 public reduction/control batch now passes4/4 across its
allocated modes, run `dddc845f-0d1c-49e2-bd3b-8a1666bcda12`,
`/tmp/s122-int-q3-sequence-result-dc78ddbe.log`: two nested-action sequence,
explicit-bind control, one-action control and empty sequence. This closes the
previous reduced public RED in conjunction with the module shared-parent
observation; the broader public aggregate and remaining runtime gates are
still pending. The strengthened heap/scalar `/mem` witness passes1/1, run
`c217a766-0769-4d77-800b-bd94b12a8986`,
`/tmp/s122-int-q6-mem-result-dc78ddbe.log`, following its recorded intended
heap-live1 RED. Credit Q6's allocated rendered-value/post-release process
observation; it does not prove macro balance or overall runtime completion.
No source edits, tests or builds were performed during this QA reconciliation.


## Q7 reload demand replay — retired (2026-09-29)

- **Retired.** The whole-file rebuild
  ([session transaction §7.3](../../design/int/session-transaction.md#73-the-watcher-and-reload-path))
  rebuilds a reloaded module from its saved source, and each rebuilt dependent
  re-demands its own instances. Reload demand capture and replay, and the two
  carrier findings recorded here against them (foreign overload ordinals
  replayed without correspondence, and replay skipped on an empty-work exit),
  therefore have no code left to hold them. Git holds the findings.
- **Kept.** Q1's REPL-turn replay: `capture_affected_mono_demands` in
  `src/worker.rs` feeds `cranelisp_typecheck::instantiate_demands`, with its
  unit rows and the Q1 replacement cells.
- **Retired units.** The two rematerialization rows and the two
  external-overload remap rows in `src/session_v4/persistent_worker_tests.rs`
  went with the code.
- **Public evidence kept.** The `repl_watch` generic-demand pair
  (`watch_reload_recovers_two_generic_demands_without_replaying_stale_expression`
  and `watch_reload_direct_import_recovers_two_generic_demands_control`)
  stays. Its prelude-export subject went RED on dependent selection, with the
  direct-import control GREEN, and turned GREEN with the provenance
  correction. Both cells are GREEN on the rebuild in QA's fresh run, which
  means the rebuilt dependent returns the changed 42/42.


## Queued filing reconciliation — delivered roster and census limits

0936 is resolved/deleted on the actual production roster2/2 and live cell
rustdoc, as recorded in [PLAN](PLAN.md#s122--0936-production-realization-roster-closure).
This supersedes the earlier unproven-roster handoff. The observed current set
is four HostPromised bodies, not the synthetic UniformRust fixture and not an
inferred single-member trajectory. 0932's vec-len and linked roster deliverables
are now both satisfied; its design owner receives that exact closure handoff.

0604's explicit no-flip retirement ruling already discharged executing guard
evidence; its remaining design census rows and the imports mirror now exist,
including all three session-init seams and the Private/intra-module corrections.
The canonical home is `design/int/int.md` §6.7.
0740/0793's design obligations are satisfied. The one remaining retirement rider
is test-owned commentary in `tests/index_race_foreground_0604.rs`: replace the
UNLOCATED/future-fix/scheduling-attribution banner and assertion prose with the
landed structural-gate/no-regression disposition, retaining the existing sweep
and defect provenance. This is a mechanical source-comment repair in the next
solution-evidence reservation, not another historical race experiment or a new
acceptance run. Do not retire the group with that rider silently outstanding.

0818 records a disclosed contaminated-probe signature and pristine control,
not attribution of the old firing environments. No retained seeded/pristine
reproduction or corroborating historical directory state was established in
this readback. The truthful disposition is an unconfirmed historical explanatory
lead; the structural0604 closure does not depend on proving it, and no further
experiment is allocated solely to recreate unavailable provenance. Preserve
this limit in the final closure carrier rather than claiming the race was
proved to be contamination or that quiet sweeps established absence. Root
retains group retirement until the commentary rider and this attribution limit
are reflected in its closing records.

Reviewer also identifies one bounded marshal evidence omission for the next
Binary/int visit: extend the existing recursive single-owner completeness helper
and cell to visit `Sexp::Annotated` and both children produced by
`alloc_sexp_pair`. Current production construction is structurally correct;
this is an incomplete allocated producer observer, separate from both Q7
behavior findings. No new matrix, production fix or public case is implied.


## Runtime evidence checkpoint — matched residual and golden limit

The final matched Q5 measurement in
`/tmp/s122-runtime-q5-final-after-dc78ddbe.log` is alloc1198/dealloc1152,
residual46, versus original1198/55=1143 and intermediate1198/1025=173. Exact
input hash, clean library tree, cleared environment, debug build and no-cache
posture match the before-state. This demonstrates1097 more deallocations and
a fixed-session residual reduction of1097; the final stage reduces the
intermediate residual by127. It is an adequate paired measurement under Q5,
not proof of zero residual, a threshold, or attribution of every surviving cell.
The RC summary alone does not distinguish remaining macro allocations, retained
session/runtime owners or another allocation class. Keep46 explicitly
unclassified in closure accounting; do not label it harmless overhead or a
newly proved leak without liveness/provenance evidence. No automatic extra
experiment or correction is allocated solely because this diagnostic is
nonzero. If a broader zero-session-residue claim is proposed, its missing
provenance must be resolved or the claim narrowed; current Q5 promises the
matched comparison, not that broader claim.

Raw public Q4 balance pair is now2/2 PASS (`0ce70208`, prefix), with backend
Q4 scoped review closed; credit successful argument-alias and nullary-result
discharge for those cases. Binary/int affected13/13 PASS (`236d2b5d`, prefix)
and its scoped review are closed, preserving both Q7 module pairs, Q1
replacement/rollback controls and Annotated completeness. These facts do not
discharge the separate public watcher transitive-provenance RED; its executing
pair is reviewed sound and its correction is in the current int reservation.

The reported14 solution-golden results are **not credited**. Independent test
review found both extractors use `CLIF(\S+)`-style name matching, omitting the
whitespace-bearing canonical executable frames. Earlier selection/diff claims
therefore cannot establish complete affected golden coverage. The queued test
correction must demonstrate extraction of those frames, then recapture/review
the allocated actual golden changes; this is repair of an existing evidence
instrument, not a new matrix or another ownership test cycle. Keep original
raw Q4, module and Q5 observations separate from the invalid extractor claim.

The runtime API checkpoint remains pending: delivered producer/consumer module
evidence and closed scoped implementation findings are credited, but corrected
golden/public watcher integration and exact generated runtime baseline
confirmation have not completed. No whole Phase-5 or S122 acceptance is given.
Root/arch have now retired0604/0740/0793/0818 with the historical-attribution
limits in bounded-contexts §6 and preserved inventory links; this supersedes
their earlier queued retirement status without claiming a proven historical
race cause. QA performed log/record assessment only, no source edits/builds.


## Watcher complete-graph ordering review basket

The provenance-selection correction's public pair2/2 and watcher14/14 remain
credited for their actual paths. New independent review identifies two
source-confirmed ordering gaps in `src/session_v4/lifecycle.rs`; executing
wrong-generation behavior is not yet established. When no node is ready,
`dependent_modules` alphabetically emits every blocked node, although that set
can contain both a dependency cycle and acyclic consumers downstream of it.
A lexically early consumer can therefore precede its dependency component.
Separately, `poll_and_reload` appends dependent selection after changed roots
in incoming order, while `dependent_modules` treats all changed roots as
already available. `src/watch.rs::poll_changes` collects changed paths through
a HashSet, so two related changed roots are not ordered by dependency.
Watcher §14.2's topological cascade is the existing authority; no API/schema
or language-cycle admission change is inferred.

One retained Binary/int correction handoff covers the complete admitted reload
graph, including changed roots. Minimal module evidence has two discriminating
shapes using the production plan assembled for execution: (1) a dependency
component with two mutually reachable nodes and a lexically earlier acyclic
consumer downstream, requiring the entire component before that consumer;
(2) two simultaneously changed roots with a dependency edge, supplied in both
orders, requiring dependency before consumer in both cases. Keep an unrelated
node outside the selected closure and assert selected nodes occur once. Reuse
current graph/selection fixtures; do not build a public cycle fixture that
violates language admission merely to reach the fallback. The component case
is an ordering-boundary observation over the admitted graph, not proof that
source cycles have gained new semantics.

Record intended order REDs before correction. The simultaneous-root case must
exercise the same complete-plan entry used by `poll_and_reload`, not only
`dependent_modules` with roots already removed; otherwise it would repeat the
blind spot. A focused executable generation observation is needed only if the
plan consumed by the reload loop cannot be directly established by that module
case. The current source makes the missing order visible, so no new timed
watcher matrix is allocated. Design owns the ordering/component mechanism
under current dependency/provenance/path admission; QA prescribes neither a
new graph API nor an implementation algorithm. Reuse the existing public
provenance pair after correction, followed by one scoped ordering review.
Previously closed Q7 remap/empty-entry/Annotated and ownership conditions stay
closed. No source/tests/builds were changed by QA during test's reservation.


## Runtime generated-baseline readiness — 2026-09-11

QA judges the delivered runtime checkpoint **adequate to present the exact
generated baseline for user confirmation**. This supersedes the earlier open
watcher-order and incomplete-CLIF-extraction statuses. It is not whole Phase-5
or S122 acceptance and does not close other sprint streams.

Watcher complete-plan ordering has intended RED (`beacb3e6`, prefix) followed
by2/2 GREEN (`a58ef193`, prefix), with the scoped independent re-review closed
without remainder. The cases exercise the production consumed plan across
SCC/downstream boundaries and both orders of related simultaneous roots. They
do not simulate OS simultaneous delivery or execute real cyclic source modules;
review accepts their composition with the public watcher evidence. The public
provenance pair passes2/2 (`be88574b`, prefix); full watcher14/14 passes
(`977c5ba4`, prefix). Existing corrected Q7 carrier/ownership evidence remains
credited, not re-opened or rerun solely for owner changes.

CLIF capture's scoped re-review is closed. Corrected extraction accounts for
all14 entries, including whitespace-bearing canonical identities:23 identity
renames, zero frames added/removed and zero instruction changes. Parser/smoke
passes2/2 (`e4a4ed06`, prefix); selftest/diff covers14/14. The complete raw
capture is `/tmp/s122-runtime-clif-complete-capture-dc78ddbe.log`. These final
results supersede the invalid original extractor claims, not merely their
filenames. No additional recapture or broadened matrix is required.

The already recorded raw Q4 balance2/2, module corrections/reviews and Q5
matched1143→46 comparison remain adequate at their allocated boundaries;46
remains unclassified, not a threshold or zero-leak assertion. Current sprint
execution additionally records Q3 aggregate scalar driver PASS (`86114587`,
prefix), alongside the recorded reduction4/4, strengthened /mem1/1, public
lifecycle/RP4 7/7 (`d8ae6fb8`, prefix) and macro alias5/5 (`41871783`, prefix).
This supersedes earlier pending aggregate/alias-filter status for those runs.

QA read `/tmp/s122-runtime-public-api.diff` and its generated summary. The
exact default-feature/default-profile generation uses the established
`--omit auto-derived-impls` format: intrinsics +38/−9, replacing nine raw-i64
consuming signatures with Owned (including `fn(Owned)` callback) and adding
the approved handle surface. The other six generated baselines are byte-identical,
including the already confirmed types baseline. The diff matches the approved
packet; ACT0955 auto-trait contraction remains untouched. This is a
source-breaking Rust signature migration, not a changed raw C/GOT/heap/platform
ABI or schema.

No further runtime evidence repair is identified before presenting this
generated diff. The user explicitly confirmed that exact generated baseline on 2026-09-11:
intrinsics +38/−9, other six unchanged. This runtime checkpoint is closed. Existing sprint-wide full-suite/other-stream obligations
remain with their allocations; lexical guard and split-environment reactor
limits remain disclosed. QA performed records/log/diff assessment only, no
source edits, builds, tests or expanded review cycle.


Runtime baseline confirmation (2026-09-11): the user's explicit yes confirms
the reviewed intrinsics +38/−9 generated delta with the other six baselines
unchanged. Earlier readiness/awaiting-confirmation paragraphs are historical
observations, not a remaining permission gate. Whole Phase5 remains pending;
ACT0955 format contraction is separate and untouched. No new assessment,
review, tests, builds or source edits accompanied this confirmation update.


## ACT0957 residual outcomes — QA closure disposition

QA read the action and its referred audit §9, METHOD §3.1 and package
CONSUMING guidance before assessing the current evidence on 2026-09-11.
All six allocated residual outcomes now have adequate completed or approved
alternative dispositions; root has closed/deleted ACT0957. This is local tooling/record
closure, not package publication or whole Phase5 acceptance.

| Residual | Completed disposition and limit |
|---|---|
| R1 | CONSUMING now limits fresh recursive-clone reproducibility to a published package revision and explicitly distinguishes unpublished local contributions. Independent package review accepts that wording. The held98436c9 revision plus authorized local changes is not proof those unpublished changes can be freshly cloned; publication/consumer-pin movement retains separate authorization. No new remote verification is claimed. |
| R3 | User-approved ownership is recorded in METHOD: sprint owns AGENTS/Codex/Copilot host guidance; technical content retains its existing owners. |
| R4 | User-approved alternative retains eleven checked-in Copilot adapters and the consistency check, without a generator. This satisfies the advisory decision, not the original proposed implementation. |
| R6 | Package transport103/103 PASS in `/tmp/s122-act0957-r6-transport-result-98436c9.log`. Both transports exercise missing-contract refusal before launch plus restored launch, and actual SIGTERM producing abandoned/exit143. Established accounting repairs remain; independent review closes R6. This is fake-provider transport execution, not live model quality or provider production testing. |
| R7 | Recoverable records preserve327 parseable telemetry rows and review sessions `375fe048-959d-4da1-ad76-4d7344cecb3d` and `db287613-bf3d-42a2-91e5-a97e002b03e6` (Claude / `claude-fable-5` / high, both exit 0); no exact historical session-to-phase join is available. That unknown is explicitly retained rather than invented. Current native S122 dispatch attribution is separate. |
| R8 | Current design guidance assigns stdlib source to dev and uses METHOD §1.2; the remaining test-guidance `/testing` mention is dated S118 authorship, not a live assignment. Owning-role review accepts the repair/disposition. |

No residual requires another test matrix, source change or historical-attribution
invention to close this action. R2/R5 stay complete. The action's stale
independent-inspection-pending text can be replaced by the reported closed
package review during root's closure recording. The exact closure carrier is
this section; root performed the sprint-owned action closure.

D7 is independent: its candidate retains five review findings and pending
project observations. Neither ACT0957 transport success nor this disposition
accepts the shared checker candidate. QA made owned-record updates only; no
source/tests, build, review repeat or publication occurred.


## D7 first project observations — instrument limits

The bounded current handoff is `/tmp/s122-d7-first-observation-handoff.md`,
covering candidate package98436c9 plus local changes, Cranelisp dc78ddbe and
Magic1dc2b246 plus their observed dirty trees. The independent permanent CLI
set reports6 PASS/8 intended RED in
`/tmp/s122-d7-candidate-cli-observed-red-v3.log`; the earlier5/5 result covers
only the original narrower fixtures. The observed failures and five independent
review findings form one current correction basket, already with dev.

Full corpus discovery observes820 Cranelisp and748 Magic documents; both
validation runs exit1. Reference-finding counts are instrument-invalid as debt
measurements: ordinary code/currency spans such as `self.impl_registry` and
`$5.25` are falsely classified as paths, alongside incompatible supported
section/shorthand interpretation. Mixed establishment counts also await a
corrected run: architecture confirms exact products/memories require their
exact establishing reference, not repetition of declared purpose; named classes
require name and purpose. The candidate's blanket purpose requirement
overconstrains exact products. Do not assign all raw establishment findings as
owner repair debt or adopt their counts as a baseline.

The permanent REDs additionally cover optional-package unverified reporting and
missing Gitlink structure, normalized finding identity, Python docstring
extraction, complete grouped text reporting and unreadable-input failure. The
real missing-link and named-target section-association controls remain
discriminating. These are corrections within the approved contract, not new
design or a new matrix. Old/new source identity mapping remains deferred until
parsing is sound; raw overlap numbers cannot authorize baseline migration.

No project adoption, reference/baseline exception, gate cutover, Magic write or
whole Phase5 acceptance follows from these observations. Detailed owner batches
and raw counts stay in the handoff rather than duplicated here. ACT0957 is
closed separately with its existing QA closure carrier; its transport evidence
does not accept D7. QA made records-only changes, with no new tests, source
edits, builds or gate.


## D7 corrected candidate — non-Markdown section boundary

Current candidate SHA256
`5d2306a26aeb3339255ca35d21395ceedbe5fc5b921a2b760b19984e45793a7a`
reports units12/12 and independent CLI19/19 PASS; prior observed/review defects
have recorded RED→GREEN. The owner-merged Cranelisp run now observes819
documents and6425 findings, exit1. These are current observations, not adoption
or baseline-exception approval; final605 mapping remains test-owned. Personal
notes and additional historical proposals are still pending.

QA examined the actual executable-path misassociation and the correction in
`check_documents.py`: only `.md` code-span targets now participate in implicit
`§` association. This prevents the reported nontext executable path from being
opened as section content, but is narrower than the published generic contract.
CONSUMING permits explicit non-Markdown document products and configured extra
suffixes, and applies section checks to live reference inputs without a
Markdown-only target restriction. Magic's actual declaration includes `.mmd`
and `.cairn`; this is not a request to recognize arbitrary binaries or invent
a new document language. No actual bad selector in those products is claimed.
Explicit Markdown-link fragment checks still use the general resolver; the
omission is specifically code-span/§ association for configured document targets.

One bounded missing acceptance observation is justified: a configured non-
Markdown text document using the already supported heading grammar, with a
valid section control and missing-section negative; retain the existing
nontext executable existence-only control. This distinguishes configured
document eligibility from arbitrary file existence without a new parser
framework/matrix. Root receives the material test need for coordination; QA
does not write/run it during test's reservation. Preserve the executable fix
and assess the exact declared-document boundary; no broad review cycle or
automatic invalidation of unrelated source-identity mapping follows.

ACT0957 remains closed at its existing closure carrier. This D7 assessment
does not accept the candidate, adopt a project declaration, enroll debt or
close Phase5. No source/tests/builds were changed by QA.


## D7 final mapping and bounded correction disposition

QA read `/tmp/s122-d7-final-parity-and-mapping-handoff.md` against current
CONSUMING. Exact605-entry reconciliation is complete:507 entries map to506
current normalized identities,69 are demonstrated repairs and29 have explained
old-only differences; zero entries are unexplained. Same-input670-document
comparison maps945 of991 legacy unique findings, with46 explained differences.
The646 candidate-only source identities remain unsuppressed new discovery.
These figures establish traceable parity/mapping, not permission to enroll
any debt; normalization merges are explicit. Mapping need not restart merely
because independent section/establishment conditions remain open.

The final observation has819 Cranelisp documents/6379 grouped findings and748
Magic documents/2346 grouped findings, both exit1, with exact artifacts and
comparability limits in the handoff. Cranelisp's280 establishment observations
include271 undeclared products and nine known relative-establishment false
findings; they are not280 accepted owner defects. No adoption/exception has
occurred. Personal NOTES and additional historical proposals remain pending.

The settled correction basket has two instrument defects and one authority-
alignment repair. Non-Markdown section checking remains the already-allocated
defect. Directory-bearing relative establishment links must resolve beside
the governing memory consistently with reference resolution; the existing
observed fixture suffices. Neither requires a new project-specific exception.

The ACT-NNNN filename-template case is not yet supported generic-placeholder
authority: CONSUMING promises explicitly classified proposed/future references
and excludes fenced examples, but does not infer template status from `NNNN`
or a project-specific naming pattern. Root CLAUDE's prose describes the
*current* naming convention, so labelling that convention future/proposed would
misstate it. The smallest truthful repair is for its sprint owner to present
the filename pattern as an explicitly labelled fenced example, using the
existing generic exclusion. Test should align that fixture to the supported
example grammar and retain its neighboring real missing-link control. Do not
add an ACT-specific exception/regex or silently generalize placeholder syntax.
This narrows the handoff's blanket classification of all three REDs as checker
defects; the current21-case18-PASS/3-RED result is preserved as observation.

Root received this single settled basket for dev/test/owner coordination.
The completed mapping is adequate for explicit later migration decisions,
subject to these disclosed instrument limits; it does not authorize blanket
baseline migration, project adoption or Phase5 acceptance. No source/test edits,
builds or broad review cycle were performed by QA.


## D7 attributed parity correction evidence

Candidate30692e8a delivers the two attributed fixes. Package units14/14 PASS
after the two intended REDs are recorded in
`/tmp/s122-d7-package-units-parity-result-98436c9.log`; unchanged independent
non-Markdown-section and relative-establishment CLI cases pass2/2 in
`/tmp/s122-d7-candidate-cli-parity-focused-result-dc78ddbe.log`. QA read the
results and bounded source changes: section association admits configured or
discovered document targets while retaining the executable exclusion; relative
establishment uses the context of the governing memory. No additional
independent review cycle is allocated. The final focused handoff follows.

The completed605 mapping remains credited as traceable reconciliation, with
zero unexplained old-only identities; none of its entries or the646 new source
identities is automatically approved as debt. Owner document work, adoption
and pending historical decisions remain separate. No broad
corpus repeat, new matrix or source/build work was performed by QA.


Independent CLI evidence is now **21/21 PASS** against candidate SHA256
`30692e8ae59a87ee876a9e3b1092d9184f4086e3e5aa023fb0c70c443e037c45`
in
`/tmp/s122-d7-candidate-cli-final-green-30692e8a.log`.
The filename fixture now represents the root's explicitly labelled fenced
example and retains a real missing-link negative control; this was an
authoring/fixture alignment, not a new generic placeholder exception.

The affected owner-merged observation covered 819 documents and reported
6,369 findings, including 272 establishment findings
(exit 1, 44.36s). Of the nine previously grouped relative-establishment
observations, eight disappeared through the contextual-resolution correction;
one was an actual owner navigation defect. The test owner repaired
`repl/AGENTS.md` to link directly to `repl/demos/AGENTS.md` using a
relative link. Its targeted candidate
classification now reports the direct token present and zero relevant findings
in `/tmp/s122-d7-repl-demos-establishment-green-30692e8a.log`. This settles all
nine allocated observations without claiming that all nine were parser defects.
The affected full observation predates that final owner-link repair and is not
silently reduced or presented as a subsequent clean run.

**Focused adequacy:** the attributed checker corrections, filename-example
alignment and affected establishment observations are adequately evidenced.
The 605-entry mapping retains its stated 507 mapped entries (506 identities),
69 repairs, 29 explained old-only entries and zero unexplained disposition;
646 newly discovered source identities remain unsuppressed. These bounded
conclusions permit continued owner-debt repair and explicit migration/adoption
work, not adoption itself, baseline exceptions, resolution of pending
historical proposals, or whole-Phase5 acceptance. No further
review cycle, repeated mapping/Magic/compiler/transport run or new matrix is
required by this correction basket.


User decision on 2026-09-11 supersedes the earlier pending personal-notes proposal:
retain `NOTES.md` locally, ignored and removed from the Git index; do not check
it in or delete it yet. Root preserves the exact bytes (SHA256
`8f458edc7f522285b06a2ea2987aa40590c771b86cd1f56a1915d39e2ac2ced8`).
This is local ignored retention, not a standing-document exemption. Earlier
candidate observations above remain historical; additional historical-class
proposals remain pending. This records the user decision without an evidence
rerun.


## D7 project gate cutover allocation

The user's current direction is implementation/integration first, exceptions
second. The shared candidate and completed mapping are adequate to proceed with
project wiring. Preserve raw findings and nonzero failure; no clean-corpus
expectation, baseline suppression or exception approval follows.

The test owner replaces the legacy invocation in `tests/citation_drift.rs` with
shared CLI/project configuration wiring and retires the old executable. Reuse
the 21 passing independent CLI cases for parser semantics. The smallest changed
wiring allocation is:

- Exercise the actual new invocation helper on a temporary valid project and
  the same project with one planted stale source symbol; require clean exit 0
  versus exit 1 with that finding, not merely any process error. Missing tool,
  interpreter or invalid configuration must fail loudly rather than skip.
- Verify project discovery includes scheduling/host/standing-review surfaces,
  records the foreign package boundary, and classifies dated review records by
  the approved history policy. Reuse existing corpus membership assertions;
  historical discovery is no longer equivalent to excluding the file entirely.
- Run the actual project gate with its checked-in configuration and no baseline.
  Preserve its raw findings and exit status. Current debt means this gate may
  remain RED; do not rewrite its oracle to accept arbitrary exit 1 as cleanliness.

Do not port the obsolete baseline-regeneration/header preservation test or
legacy lifecycle exemption as current policy. Shared CLI fixtures already cover
rule semantics; project class decisions remain in the approved declaration.
No second parser matrix or broad review loop is allocated.

[Reconciliation evidence](s122-document-checker-reconciliation/README.md)
preserves the exact legacy baseline bytes and all 605 mapping entries in order.
QA verified that each mapping entry matches its original baseline entry. These
are historical data, never shared-tool suppression inputs. The test owner may
retire the old active baseline path with the executable once this carrier is
present. Remaining owner repairs and any specifically proposed exceptions are
subsequent work; pending historical proposals and whole Phase5 remain open.

## D7 integrated project gate — adequacy and remaining conformance

Delivered wiring meets the bounded cutover allocation. The project test invokes
shared CLI plus `standing-documents.toml` without a baseline. Final focused
nextest evidence is two passing controls (sound/planted source symbol through
the actual invocation helper; discovery/package boundary), plus the actual
project conformance gate RED, exit 1. The gate rejects invocation failure and
requires exit 0; known debt is not normalized into success. Evidence:
`/tmp/s122-d7-project-integration-final-nextest.log` (SHA256 prefix `fa00098c`).

The observation reports 820 documents, 6,022 unsuppressed findings at 7,714
locations, historical182/proposed348/unverified0. Required scheduling,
Claude/Copilot, standing and dated review, configuration and reconciliation
paths are present; no foreign package documents are traversed. This is a specific
integration observation, not a clean corpus or a repair comparison against prior
runs with different inputs. Candidate SHA256 is unchanged:
`30692e8ae59a87ee876a9e3b1092d9184f4086e3e5aa023fb0c70c443e037c45`.

QA read the invocation and declaration. Existing sprint/review/architecture
history policies are retained; deferred historical exclusions are not silently
granted. Other classes named historical remain live by default. Local ignored
notes have no standing-document exemption. Review class establishment remains
visible for its owner to repair. The old executable and active baseline are
retired; exact legacy bytes and all 605 ordered mapping entries remain in the
reconciliation carrier and are never passed to the shared checker.

**Disposition:** integration and allocated wiring evidence are adequate;
project document conformance is explicitly RED. Continue owner repairs and
specific exception decisions in the user's requested order. No new parser
matrix, review cycle or whole-Phase5 acceptance follows. QA ran no builds/tests.


## Final integration failures — classification and allocation

QA read, and did not re-execute, the default-suite logs (5,963 pass / 6 fail
at classification; 5,968 pass / 1 fail / 1 skip after the corrections below,
the sole failure being document conformance), the agent feature-lane logs
(81/81; agent module tier with its imports and prelude consumers 175/175), the
agent fixture review, the harvest correction review and the agent lookup
correction review. Uncommitted product changes are confined to `src/agent/`
and `src/repl/commands.rs` and cannot reach CLIF emission.

| Failure | Class and attribution | Owner and bounded delta |
|---|---|---|
| `golden_clif_w0b_{ctor_def,synth_accessor,multisig_variant,expr_disposition3}` | Maintenance check: stale instrument and stale golden; no compiler defect. Actual output differs from each golden only by whole missing constructor-instance frames. `tests/golden_clif_w0b.rs` extracts frame names with `\S+`, which cannot match the canonical whitespace-bearing instance names; this third extraction site was not among the two corrected earlier in S122. Control: `tests/fixtures/clif_baseline/golden/f1_machinery.clif`, captured by a corrected extractor, holds the `IO.Pure` Int instance under its canonical name with an instruction body identical to the w0b golden's `primitives/IO.Pure$Int` frame. | `test`: adopt the line-anchored extraction already used by `tests/ownership_fences.rs` and `tests/scripts/clif_golden.sh`, retaining the duplicate-frame and zero-frame errors; then re-baseline 01–04 scoped to the canonical rename (frame header, end marker, `function %` line and sort position). Any instruction, signature or frame-count delta in 01–04 refutes this attribution: stop and return to `qa`. Bring MANIFEST focus-frame names, line counts and the attributed re-baseline entry current. |
| `golden_clif_w0b_macro_clause` | As above, plus one attributed emission change. The dropped frames are the `IO.Pure` and `SList.SCons` instances. `twice$macro-clause$0` additionally gains one `call fn5(v1)` (`colocated u0:40`, void `(i64)`) before `return`, with its `sig8`, `fn5` and two alias lines: the clause parameter release of the delivered Q4 all-Owned clause convention ([macro-turn ownership](../../design/int/macro-turn-ownership.md)). `u0:40` is the glue the golden's `SCons` frame already calls on its `Sexp` field. | `test`, same change: re-baseline 05 with the delta attributed to the Q4 clause-preparation seam. Admissible delta is the canonical renames plus exactly that release-family addition in the clause frame, with `user::main` unchanged. Anything else returns to `qa`. |
| `citation_drift::project_documents_conform_to_the_checked_in_declaration` | Maintenance check: known unsuppressed debt; no new finding. The log's 2,519 finding identities equal the last recorded stable-tree report exactly (none added, none removed; 3,088 locations; 182 historical). One document was added and carries no finding. | Remains RED. Acceptance depends on the user's specific disposition of the remaining debt at the S122 acceptance gate: owner repair or a named exception. No baseline or blanket exception is implied. |
| `agent::set_doc_non_function_target_e2e_refused_not_recorded_neg` (feature lane) | Corrected; evidence adequate (see the lookup-correction adequacy below). Product defect, `src/agent/pull.rs::apply_docstring_edit`; the fixture conforms. `repl/spec` §17.15.4 face 2 names an ADT constructor as a locally resolving non-function whose refusal must make clear that only a function's docstring is recorded; face 1 (`no such definition`) is reserved for a name with no local definition. With the bare-constructor fixture the run reaches the refusal and prints `no such definition: Red`. No success line appears and `/doc Red` shows no docstring, so the honesty half holds and only the stated reason is wrong. Mechanism, read at its seam and not executed: a sum constructor is stored under `member_key` (`Color.Red`, `adt_build.rs`), its bare spelling is a name candidate only, and the edit looks the target up with the binding-only `SymbolTable::get`. Executed control: the module unit `set_doc_non_userfn_refused_not_recorded` installs a bare-keyed extern and receives the face-2 message (134/134). Refuter: a current-module product constructor or type name, both bare-keyed, also answering `no such definition`. Coverage attribution: the unit's only non-function variant was bare-keyed, and the e2e could not execute from S115 until this fixture repair in a lane outside the default suite. | `dev` (`src/`): a target whose spelling has a current-module terminal candidate that is not a plain function body takes the face-2 refusal; an import-only or undefined name keeps face 1 (`set_doc_missing_target_e2e_refused_no_false_recorded_neg` is the standing negative control). The existing e2e is the observed-RED reproduction. The correction carries one module unit installing a sum constructor through the ADT funnel, observed RED before the fix, asserting the face-2 message and an unset docstring. No further e2e and no public-API change is expected; `name_candidates` is already public. `test`: add the `// defect:` line (`class=resolver-mirror locus=src/agent/pull.rs::apply_docstring_edit found=S122 owner=/dev`). |
| `agent::harvest_in_scope_shows_name_sig_docstring`, `agent::harvest_budget_degrades_grain_not_truncates_neg` (feature lane) | Corrected; evidence adequate. The seam observation separated the rivals (names and prelude-owned control passed, the re-export leg failed), the feeder-3 correction resolves each name through its public candidate to the defining module, and the discriminating unit went RED to GREEN for that reason. Both e2e pass and observe the primitive classification and docstring, which require the resolved home. Independent review: no blocking finding. | `dev`: formatting and the one-line rustdoc repair (review F2); mechanical, no re-review. Review A1–A3 are not required: the home-module half of the fix is observed by the e2e, and no detector is warranted for an unknown ambiguous prelude name. |

Residual intake, classified. None gates the corrected harvest seam.

| Intake | Class | Allocation |
|---|---|---|
| Explicit-import in-scope feeder reads `all_symbols()` (bindings only) | Observed and corrected; evidence adequate (see the lookup-correction adequacy below). At intake: suspected defect, unobserved. §17.18.1 requires explicitly imported symbols in the block; the mechanism matches the one observed in feeder 3; the harvest e2e covers own definitions and the implicit prelude only, so the provenance twin is missing. | `test`: one explicit-import twin of `harvest_in_scope_shows_name_sig_docstring` with the same assertions. RED is the reproduction and goes to `dev` (`src/`) with a module unit on the same candidate path; GREEN refutes the intake and the twin stays as coverage. |
| Context exports arm uses `public_symbols()` while `/exports` resolves candidates and filters internals | Same consumer family; advisory model context; no requirement fixes the grain and no wrong outcome is reproduced. | No observation now. `design/int/agent.md` §5.2 records the divergence as an open design question. `design` (int) decides convergence on the `/exports` producer; if adopted, one twin cell (context export names equal `/exports`) accompanies it. |
| Pin narrower than "full current-module source" (types, traits, impls, file-loaded definitions absent) | Authority and realization disagree; not a defect until the owner chooses which moves. | `design/int/agent.md` §5.2 now states the delivered admission rule and records the narrower pin as an open design question; `repl/spec/17-embedded-agent.md` §17.8.1 describes disclosure of the full current-module source. The decision remains `design` (int)'s, with `spec` if the disclosure wording moves, raised through `sprint`; `qa` allocates after it. |
| `prelude_implicit_names` holds the prelude table guard across a second `symbol_tables` read | Latent safety residual in a shape FIXME 0666 already retired in harvest; present before this change and not widened; reached by `/imports` and every context dump. | `dev` (`src/`): collect-then-resolve, the constructive repair. No detector or stress cell. Delivered for this function; review found it correct. |
| `src/AGENTS.md` and `format.rs` said `/doc` follows the import chain through the identity helper `resolve_entry_for_display`, since removed (final section); stale `defined_symbols()` mentions in `design/int/agent.md` and `harvest.rs` comments | Stale records. `/doc` on a re-exported primitive and on a constructor is observed working. | The `src/AGENTS.md` and `format.rs` `/doc` claims are repaired with the `/imports` guard correction, and review confirmed the new text against source. The `defined_symbols()` mentions are gone: a search of `design/int/agent.md` and `src/agent/` finds none. No evidence. |

- Review A1 and A2 are mechanical comment repairs with root. A3 is accepted:
  the cap unit guards the Haiku ceiling only and is not a general budget guard;
  ACT-0960 stays deferred.
- Review R1: pin admission of `Overloaded` and `Macro` affects advisory context
  only and has no reproduced wrong outcome. No observation is allocated.
  `design/int/agent.md` §5.2 block 1 now states the admission rule as callables,
  overload groups and macros that are not internal listing entries. Read at its
  seam, `harvest.rs::push_module_full_source` admits exactly those declaration
  kinds with the same internal-listing filter, so the restatement excludes no
  class the pin admits and no observation is reconsidered.
- The agent feature lane is outside the default suite, so default-suite green
  does not cover it. S122 agent acceptance needs the lane green, or each RED
  traced to an owned filing. The set-doc and harvest defects both entered as
  unmigrated binding-only reads in `src/agent/` and stayed unseen because
  nothing executed the lane; running it at each Phase-5 checkpoint is the
  control, not a per-site detector.

### Agent lookup corrections — adequacy

The bounded agent corrections are adequate against the allocation above.

- **Set-doc refusal.** The sum-constructor unit, installed through the ADT
  funnel, failed before the fix with `no such definition: Red` in place of the
  function-only reason; the e2e failed at the same assertion. Both pass after.
  The bare-keyed, import-only and undefined-name controls passed on both sides.
- **Explicit-import feeder.** The twin passed its import-resolution setup
  assertion and failed at the first `add-i64` assertion with an empty block
  line; the module unit failed on the absent defining-module entry. Both pass
  after. The implicit-prelude original passed on both sides, which separates
  this feeder from feeder 3.
- **Review.** Fresh `review` (`src/`), static: no blocking finding; the three
  corrections match their rows. QA did not see an independent re-run; the logs
  are root's.
- **Limit.** The import-only set-doc control detects a cross-table resolve and
  any write to the imported function. It does not detect a candidate pick that
  ignores the source module, which still answers face 1. No requirement rests
  on that distinction, so no cell is added.

Review findings, classified. None gates the agent lane.

| Finding | Class | Allocation |
|---|---|---|
| R1: the explicit-import twin is a reproduction without a `// defect:` line | Maintenance check (defect-corpus notation). Class token `enumeration-miss`: the in-scope enumeration omitted the explicit-import candidate source. It is not `resolver-mirror`; no name was resolved on a divergent path. | Root, mechanical, no test run or re-review: `// defect: class=enumeration-miss locus=src/agent/harvest.rs::push_in_scope_block found=S122 owner=/dev`, directly above the twin's `#[cfg(feature = "agent")]`. |
| A1: a plain function under a second same-module spelling | No producer found; recording on the canonical function satisfies the honesty contract. | None. Refusing on a spelling mismatch would have a lower carrier strengthen §17.15.4. |
| A2: `handle_imports` holds the current-module table guard across `resolve_to_definition` and `prelude_implicit_names()` | Corrected; evidence adequate (see the `/imports` guard adequacy below). At intake: latent safety residual, same family as the `prelude_implicit_names` row; no failure reproduced; slash-command path only. | Delivered by `dev` (`src/`): collect-then-resolve. No detector, stress cell or action. |
| A3: the units report overstates the import-only control | Report wording; the test is unchanged. | Root integrates the wording QA supplied with this judgment; the limit is stated above. |
| A4: one spelling with two foreign sources renders once | Advisory model context; no requirement fixes the grain. | None. |
| A5: the resolve, internal-listing and special-form filter sequence repeats at four sites | Corrected with A2. The resolve and internal-listing pair has one site, `listable_definition`, with three consumers; special-form exclusion stays with the two callers that apply it, because `/imports` categories never did. | Delivered with A2. |
| A6: `design/int/agent.md` §23.1 feeder list contradicted the delivered feeder 2 | Stale record under the stale-records row. Repaired: §23.1 feeder 2 now states name candidates from another source module, resolved with `resolve_to_definition` and filtered as feeder 1, which matches `explicit_import_sources` and `listable_definition` as read. | Closed by `design` (int). No evidence. |
| A7: typographic apostrophe in the `push_in_scope_block` rustdoc | Nit. | Root, mechanical. |

### `/imports` guard correction — adequacy

The A2 and A5 correction is adequate against its allocation.

- **Guard lifetime.** Read at its seam: `explicit_import_sources` returns owned
  pairs and releases its table guard; `handle_imports` holds no guard at any
  `listable_definition` call; the root-table guard closes before
  `prelude_implicit_names()`. The property is constructive at these sites.
  Nothing executes the lock-order hazard and none was reproduced, so no
  red-to-green exists or is owed.
- **Behaviour preservation.** Root's logs: the twelve `/imports` e2e pass
  (12/12), the agent lane passes with both `harvest_in_scope_*` cells (81/81),
  and the module tier passes with the new own-definition exclusion unit
  (176/176, one more than the prior 175). QA read the logs and did not re-run
  them; no format or lint log was supplied.
- **Review.** Fresh `review` (`src/`), static: no blocking or required finding.
  ADV-1 (`resolve_entry_for_display` was an identity step with live call sites
  and stale "chain" narration in `src/eval.rs`, `src/repl/format_type.rs` and
  `src/session_v4.rs`) is delivered and judged in the final section.
  ADV-2 (the unit's positive leg is loose) needs no change: the filtered-view
  and negative assertions discriminate the rule the helper single-sources.
- **Limit.** The family is not closed by construction: a new caller can still
  hold a table guard across `listable_definition`. The rustdoc states the
  obligation.
- **`/exports` (ADV-3) — delivered, adequate.** `handle_exports` collects the
  public candidates as owned `(spelling, source)` pairs in one statement, so
  the table guard drops before the loop calls `resolve_to_definition`. The
  loop order and the internal filter, keyed on the exposed spelling, are
  unchanged. The property is constructive at this site, read and not executed.
  The five allocated preservation cells pass in root's default-suite run:
  `exports_lists_public_symbols_after_defn`,
  `exports_neg_nonexistent_module_not_found`, `exports_no_arg_shows_usage`,
  `exports_show_ctor_once_canonical` and
  `layout_cross_command_list_exports_byte_identical`. No separate review was
  requested: the hunk is the allocated shape and carries no new material risk.
  Folding into `listable_definition` still waits on `design` (int) choosing
  the filter key. ADV-1 is delivered; the final section judges it, and it gates
  nothing here.
- **Format and lint.** Root's clippy run exits 0, and its warnings and the
  `cargo fmt --check` differences all sit on lines this basket did not touch.

The Haiku 2/2 observation stands and ACT-0960 stays deferred. Document
conformance remains RED at 2,519 findings over 3,088 locations with 182
historical exclusions, the counts recorded above; QA compared counts, not
identities, for this run. Whole Phase-5 acceptance remains open.

## Identity-helper removal and the qualified-display lead

### `resolve_entry_for_display` removal (ADV-1) — delivered, adequate

Class: maintenance of a private surface; no condition is added, changed or
retired. At `HEAD` the helper returned `(entry.clone(), current_module.clone())`,
so each caller already held the tuple it now uses. `arch` and `design` (int)
confirm that no guarantee rests on it.

- **Plausible wrong outcome.** A caller substitutes the wrong variable for the
  forwarded tuple, so a declaration prints under the wrong home or with the
  wrong entry. A type mismatch cannot compile; a same-typed swap can.
- **Diff, read by QA.** The helper and its seven call sites are gone; a search
  under `src/`, `crates/`, `tests/` and `design/arch/` is empty. Each site
  binds the pair its unchanged producer returns: `eval.rs` renames the tuple
  slot to `fq_module`; `handle_sig`, `handle_doc` and `handle_info` destructure
  `resolve_entry_arg`; the two `format.rs` sites and `search.rs` take
  `lookup_with_prelude_fallback*` directly. No hunk changes which lookup a
  caller uses, its arguments or its precedence. The remaining removal hunks
  are comments, plus two assertion-message strings in
  `tests/repl_introspection.rs` that assert nothing new.
- **Executed evidence, root's logs.** Every source and test edit predates the
  rebuilt binary and the logs. All nine allocated e2e cells
  (`repl_introspection` ×5, `repl_mod_devloop` ×2, `search` ×2) and the four
  `bare_primitive_value_path_tests` units pass in the full run: 5,970 run,
  5,969 pass, 1 skip, and the single RED is the document-conformance gate
  already recorded above. The targeted lane passes 267/267. No test was added:
  an output-preserving deletion has no red to observe.
- **Format and lint.** Clippy exits 0 and none of its warnings sits on a line
  the removal touched. `cargo fmt --check` reports the locations known before
  the change; `src/repl/mod.rs` moves from 1015 to 1010 by line shift only.
- **Documents.** Root's checker comparison: 710 documents, 2,284 findings,
  160 removed and none introduced against the cohort baseline. QA took the
  counts from root and did not re-derive identities.
- **Independent review: not triggered.** The three waiver conditions hold:
  the search is empty, every non-comment source hunk is a tuple pass-through,
  and the cells pass.
- **Limits.** The rewritten comments and `src/AGENTS.md` sentences are read,
  not executed; the checker validates their references only. The stale
  `Import`-edge narration `dev` listed elsewhere in `src/` and other crates is
  outside this change and stays with those surfaces' next `dev` pass. This
  judgment covers the helper removal only; whole Phase-5 acceptance remains
  open.

### Qualified re-export spelling at the prompt — defect, corrected

Class: acceptance evidence for `repl/spec/03-slash-commands.md` §3.8,
`spec/08-modules.md` §8.4.6 and `repl/spec/17-embedded-agent.md` §17.1, which
`spec` reads as settling the case without a ruling. It is independent of the
helper removal above.

- **Defect.** With the project prelude `(export [primitives [*]])`, the prompt
  line `prelude/add-i64` printed
  `:(Fn [primitives/Int primitives/Int] primitives/Int) <closure>` while
  `/sig prelude/add-i64` printed the `primitives/add-i64 ; primitive - Add`
  line. Binary surface, `owner=/dev`, class `resolver-mirror`.
- **Cell.**
  `repl_introspection::qualified_reexport_bare_display_parity_with_sig_neg_not_closure`:
  the two primary lines are equal, name `primitives/add-i64`, and the first is
  not `<closure>`. In-cell control: `primitives/add-i64` against its `/sig`
  form. The bare control is
  `bare_primitive_parallel_paths_converge_on_same_attribution`.
- **Observed.** RED at the `<closure>` assertion with the control leg passing
  (`.local/s122-display-red-followup.log`), so qualified introspection was not <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  broken generally; GREEN after the correction
  (`.local/s122-display-final-green.log`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Mechanism.** Not observed at its seam. The control localises the fault to
  the re-exporting qualifier; `design` (int) reads it as the same cause as the
  listing defects below — several resolvers for one displayed identity — and
  one correction closed both. The cell carries the shared seam tag.
- **Unallocated.** A re-exporting qualifier that still exposes several
  terminals; see the listing rule's "Not allocated".

### In-scope candidate display — listing rule

Class: acceptance evidence for the user ruling recorded in
[SPRINT](../../sprints/archive/sprint-122.md) §"In-scope introspection — current ruling",
as `spec` records it in `repl/spec/04-self-documentation.md` §4.1.11 and
`repl/spec/03-slash-commands.md` §3.8. Delivered and observed; the listing
rule's requirement rows carry the cells below as their bands.

**Rule as evidence reads it.** A bare spelling lists every in-scope canonical
candidate, whatever the candidates' types, with no warning or error at import
or at lookup. A use of the spelling resolves under `spec/08-modules.md`
§8.6.5 exactly as before, so a use the candidate set cannot decide is still
the existing use-site ambiguity error. Display compares no types; no equality
policy and no generic-equality cell exists for it. Conflicting imports stay
legal; the user defers that language question.

**Defect intake.** Root's corrected probe
(`.local/s122-b2-collision-observation.json`): with a prelude `foo` on `Int` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
and a local `foo` on `Bool`, bare `foo` and `/sig foo` print only the local
declaration, while `(foo 1)` selects the prelude's. Under the ruling that omission is a
defect of the binary surface (`owner=/dev`, class `resolver-mirror`). Observed
once outside the suite and again in it; CD-1 is its permanent record. `design`
reads the cause as a tier-first single-answer lookup; not observed at its seam.

**Conditions.** Each cell is one isolated REPL session over monomorphic
primitive types, asserts by substring, and compares bare and `/sig` output as
unordered line sets. CD-4 and CD-7 are retired with the type-equality policy.

| Id | Condition | Plausible wrong outcome | Fixture and observation | Observed before the fix; all GREEN after |
|---|---|---|---|---|
| CD-1 | Local and implicit-prelude candidates both list, at bare lookup and `/sig` | One candidate shown by tier; the other omitted | Prelude `foo` on one primitive type, local `foo` on another; bare `foo` and `/sig foo` each carry a primary line for the prelude's `foo` and one for the local `foo`, each fully qualified and with its own type, and neither `unbound` nor `ambiguous`. In-cell control: a call whose argument selects the prelude candidate still evaluates | RED observed: listing, 1 of 2 lines, `prelude/foo` dropped. Control, parity and no-rejection legs passed |
| CD-2 | The same for two explicit imports — provenance twin of CD-1 | Two imports fall through to another tier or to `unbound` | `a/f` and `b/f` on different primitive types, both imported; same assertion over `a/f` and `b/f` | RED observed at the no-rejection leg: bare `f` answers the use-site `ambiguous bare name` error. Control passed; the `/sig` face was never reached |
| CD-3 | Identically typed candidates list the same way; only a use is ambiguous | The import line or the lookup warns or errors early; one candidate hidden; or listing relaxes the use and a call silently picks one | `a/f` and `b/f` both `(Fn [Int] Int)`. Lookup session: the import line, bare `f` and `/sig f` produce both primary lines and no `ambiguous`. Use session, same fixture plus `(f 1)`: the existing use-site ambiguity diagnostic, which also shows the fixture collides | RED observed at the no-rejection leg, bare session: the import turns are silent and bare `f` answers the use-site ambiguity error. The `/sig` session was never reached. Use session GREEN observed |
| CD-5 | One terminal reached by two import paths is one candidate: one line | Exposures listed instead of terminals, so a declaration prints twice | Import `a/f` directly and through a re-exporting module; bare `f` prints exactly one `a/f` line | GREEN observed, both legs; negative control for CD-2 |
| CD-6 | `/info` and `/doc` list every candidate too | A command keeps its own single-answer lookup | Over the CD-1 and CD-3 fixtures, `/info` and `/doc` of the bare name each name both canonical declarations and print no `ambiguous`. §4.1.11 adds no per-command format, so nothing else is asserted | RED observed, one cell per command and fixture. CD-1 fixture: `/info` names only the local declaration and `/doc` prints only the local docstring. CD-3 fixture: `/info` and `/doc` each answer `unknown symbol 'f'` |
| CD-8 | A candidate set holding a result-only-polymorphic nullary constructor still lists in full at bare lookup | The prompt gate describes only when every member describes, so one value-path member sends the whole turn to evaluation: the §8.6.5 use-site `ambiguous` error, or one candidate picked | `a/Empty`, a nullary constructor of a parameterised `a/Box`, and `b/Empty : (Fn [Int] Int)`, both imported; bare `Empty` names `a/Box` and `b/Empty` and prints neither `ambiguous` nor `unbound`. The constructor line's form (§1.5.1 or §4.1.2) is not asserted. Control, reused: `prelude_option_none_value_display_neg_definition_metadata` keeps the single-candidate §1.5.1 form | RED observed at the no-rejection leg: bare `Empty` answers the use-site `ambiguous bare name` error naming `a/Box.Empty` and `b/Empty`; the import turns registered, so the fixture is sound. The reused control passed in the same run |

**Observed.** Red-to-green per cell; no planted fault is added.

| Run | Log | Result |
|---|---|---|
| First eight cells | `.local/s122-display-red.log` | 2 pass, 6 fail; reused guards 142 pass (`.local/s122-display-controls-before.log`) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Ten cells, lead control first, one cell per command | `.local/s122-display-red-followup.log` | 2 pass (CD-5, CD-3 use), 8 fail, each for its allocated reason | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| CD-8 and its control | `.local/s122-display-edge-red.log` | 1 fail for the allocated reason, control pass | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| After the correction: module tier, [introspection](../repl_introspection.rs), facade rows, `spec_08_*` | `.local/s122-display-final-green.log` | 1131 of 1131; all eleven cells, the reused control and the `dev` seam units pass | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Full suite | `.local/s122-display-final-default.log` | 5983 of 5984; the one RED is the document gate below | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Agent lane, isolated target | `.local/s122-display-final-agent.log` | 81 of 81 | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- Every RED was a §4.1.11 or §3.8 violation on a fixture its control proves
  sound; none was a fixture or harness failure. All faces fell inside the one
  binary-surface pass `design` (int) records; no import-policy change
  followed.
- Faces, by provenance and surface: prelude-plus-local **omitted** a candidate
  (CD-1, CD-6 over that fixture); two distinct imported terminals made bare
  lookup **fall through to evaluation**, which correctly raised the §8.6.5
  use-site error, and made `/info` and `/doc` answer `unknown symbol` (CD-2,
  CD-3, CD-6, CD-8).
- Controls that discriminate: CD-5 leg A differs from CD-2 only in reaching
  one terminal instead of two, and listed; each red fixture's use still
  resolved the full candidate set. The introspection surfaces and use-site
  resolution answered one spelling differently — the `resolver-mirror` class,
  observed as behaviour. Which reader answered was `design`'s code reading;
  no cell names a function as the mechanism.
- The nine red cells, the lead included, carry
  `// defect: class=resolver-mirror locus=binary-introspection-lookup found=S122 owner=/dev`.
  The locus is the seam name and stays. `test` appends `fixed=S122/<sha>` and
  puts CD-8's comment in the past tense in one pass once the commit exists.
- Limits. The pre-fix `/sig` faces of CD-2 and CD-3 were never reached; the
  post-fix listing assertions force both line sets non-empty, so their parity
  now discriminates. Cells compare canonical names and unordered line sets,
  not order, wording or the constructor line's form.
- The full suite's one RED is
  `citation_drift::project_documents_conform_to_the_checked_in_declaration`:
  2,282 corpus findings under the D7 no-baseline adoption, none on a line this
  change touches. It is a maintenance check; its debt is D7's and it does not
  gate this acceptance.

**Reused, unchanged guards — no new cell.**

- Import registration and use-site selection: the §8.6.4–§8.6.5 matrix in
  [name shadowing](../spec_08_name_shadowing.rs), including
  `def_over_import_repl_rejected`, the `def_over_prelude_*` trio,
  `mode_parity_def_over_import_same_rejection_all_modes` and
  `reuse_by_reexport_same_terminal_dedups`. These must stay green; a change in
  any of them is a regression, because the ruling changes no language
  resolution.
- In [introspection](../repl_introspection.rs): single-candidate display
  (`sig_shows_type_signature`,
  `bare_primitive_parallel_paths_converge_on_same_attribution`), one
  declaration's overload arms (`display_overloaded_fn_shows_all_variants`),
  private qualified members (`private_fq_member_errors_not_displays_mode_uniform_neg`)
  and lookup leaving definition display intact
  (`bare_lookup_does_not_corrupt_info_and_source_definition_display`).

**Not allocated.**

- The lookup-shape × surface product is not enumerated e2e. The delivered
  interior is one candidate query that the prompt, `/sig`, `/info` and `/doc`
  consume (`design/int/int.md` §3.3), so the bare/`/sig` twins and CD-6
  pressure that single path. Per-surface resolution returning there reopens
  this allocation.
- Candidate classes other than functions get no cell of their own: each
  candidate prints by its existing class rule, which the reused guards cover
  one candidate at a time.
- Display order and exact wording: cells compare unordered line sets and
  canonical names only.
- A candidate set holding a zero-argument macro: a bare zero-argument macro
  reference is an expansion, a use that precedes lookup (REPL §4.1.6 and
  bare-symbol expansion, `spec/09-macros.md` §9.5). Use-site selection governs
  that turn; the listing rule does not. The
  prompt gate yielding that turn conforms. Which declaration the use then
  selects is `cranelisp_types::resolve_macro_head`'s language behaviour in
  every mode, outside the display surface; unobserved.
- Private qualified members at `/sig`, `/info` and `/doc`: refusal is required
  by `spec/08-modules.md` §8.7.3, and `/sig` prints what bare lookup prints
  (`repl/spec/03-slash-commands.md` §3.8). The commands
  and the prompt share one candidate query, so
  `private_fq_member_errors_not_displays_mode_uniform_neg` pressures that
  path; no command twin.
- `describe_symbol` had no requirement, design condition or production
  caller. `dev` deleted the chain with its two `collect_related` unit cells,
  and `test` dropped the name from
  `facade_pif_rows::row_42_read_side_accessor_methods_exist_on_compiler_session`,
  a source-presence maintenance check. No replacement cell.
  `rev3_describe_symbol_resolves_primitive_via_facade_method` observes `/info`
  behaviour and stays.
- A qualified spelling whose re-exporter exposes several terminals, the other
  name-taking commands, `/search` and the agent's in-scope checks are outside
  the bare-name rule as ruled; no cell until `spec` text or sprint scope
  covers them.
- Accepted residual, as `design/int/int.md` §3.3 records it: the legacy
  tier-first helper still answers three membership readers and two display
  readers — `/search`'s exact in-scope hit and the sole-candidate
  nullary-constructor value display — so single provenance holds of the
  listing, `/sig`, `/info` and `/doc` only. Asserted with a named falsifier
  (`/search foo` over the CD-1 fixture), not executed; no cell.
- Import conflict policy is deferred to ACT-0961; nothing here observes it.

**Module evidence (`dev`, binary surface).** Unit cases at the candidate-query
seam: none, one and several candidates; identically typed candidates both
returned; a lookup result is not a defining turn; the qualified re-export
spelling resolves through the same query as its `/sig` form; and
`eval::tests::polymorphic_nullary_ctor_lists_among_several_candidates`, which
runs the sole-candidate and several-candidate dispositions over one fixture.
The terminal-deduplication unit pins int's reliance on the table's canonical
keying only; CD-5 carries the distinct-path evidence.

**Adequacy.** The class stands: nine acceptance cells red-to-green for the
stated reason, two controls green on both sides, reused guards green, and an
independent finding-scoped review with no surviving blocking or required
finding (R1–R3, A1–A4 closed). Format shows no drift in changed hunks.
The remaining lanes are observed, not assumed: the agent lane through its
launcher, because `src/agent/harvest.rs` reads the same lookup, 81 of 81
(`.local/s122-display-final-agent.log`); clippy on the binary surface with no <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
error, no dead-code or unused lint after the deletion and no lint inside a
changed hunk (`.local/s122-display-final-clippy.log`; no pre-change count was <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
recorded, so the comparison is by location); and the `public-api.txt` set
unchanged, its drift guard green in the full run. Evidence is adequate for the
listing rule and the qualified lead.

## Reuse of an IO value — defect allocation

Authority: the user's ruling of 2026-09-21, recorded at the
[reuse checkpoint](../../sprints/archive/sprint-122.md) and scribed in `spec/10-io.md`
§10.8.1: IO values are reusable descriptions of work; every forcing is
interpreted as the first is; refusing a reused `Pure` is a compiler defect;
memory safety is preserved while ownership is corrected, and removing the guard
alone is not a fix. The proposed correction is `arch`'s retain-on-force rule in
`design/arch/total-concreteness.md` §3.4 — a published `Pure` node is never
written, a force of an `Owned(glue)` payload mints the consumer's reference, and
node teardown discharges the node's own reference under both dispositions.
`design` (intrinsics) owns its interior. This section allocates evidence for the
`Pure` correction only. That correction is private to intrinsics; the only user
gate in this area is a public-API proposal, which it does not make.

This section supersedes the expected-error observable of cell 1 in the
[S121 shared-`Pure` allocation](s121-test-plan.md#31-r1--shared-pure-double-force).

**Observed.** Root's single `--run` observations
(`.local/s122-r1-root-observation-result.md`) and the authored pair, red and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
green for the allocated reason (`.local/s122-io-reuse-test-log.txt`): <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

| Source | Differs from control by | Observed |
|---|---|---|
| `(let [p (Pure 7)] (bind p (fn [a] (Pure a))))` — control | — | exit 7 |
| `(let [p (Pure 7)] (bind p (fn [a] p)))` — reuse | the continuation returns `p` | exit 1, `runtime panic: Pure node forced more than once` |

The control discriminates the mechanism: a second force of one node. The
message has one emission site, `io.rs::force_pure_node`. The defect entered at
the S121 once-only force ruling, which no requirement carried; the claim
realizes that ruling as designed. Class `wrong-reject`.

**Not observed, and not inferred from the above.** Concurrent reuse (the two
`race` probes returned 7 and do not show a second lane forced the node); reuse
of a `Launch` or `EffectPoll` node. `Effect` reuse is observed and is separate
intake — see [the probes](#effect-and-launch-probes--diagnostic-separate-from-the-pure-defect).

### Conditions

| ID | Class | Condition | Plausible wrong outcome | Layer, owner | State |
|---|---|---|---|---|---|
| IOR-1 | acceptance | One `Pure` value forced twice in sequence yields its value each time: the reuse source exits 7. | refusal (today); a second force yielding a stale or zero value | e2e `--run`, `test`: `tests/spec_10_io.rs::run_mode_reused_pure_yields_its_value_on_each_force` | green since the retain-on-force correction; observed RED on the refusal first |
| IOR-C | acceptance control | The control source exits 7 before and after. | a harness, import or exit-path fault posing as the defect or its fix | `tests/spec_10_io.rs::run_mode_fresh_pure_per_force_yields_its_value_control` | green |
| IOR-2 | safety fence | The reuse shape with a `String` payload: both forced values contribute to the exit code, and the marginal allocation balance against the fresh-node twin is exact, with `CRANELISP_RC_DEC_CHECK` armed. | a force that still moves the payload on some path — the claim deleted without the retain, or a move kept for a fresh or uniquely-held node — so the payload is released twice or read after release. IOR-1 stays green under all of these: a scalar has no second owner | e2e, `test`, the `platform_pure_string_*` marginal-pair harness in `tests/spec_10_io.rs`; subject and control differ only in `p` versus a second fresh `Pure` | `tests/spec_10_io.rs::platform_pure_string_reused_node_yields_payload_to_each_force_and_balances`: green, exits 17 and 17, marginal 0, seam checks armed. The balance leg read −2 until the [IOR-5](#scope-result-bind-leak--intake) correction and flipped with it unchanged, as predicted: no second cause |
| IOR-3 | — | One heap `Pure` forced on two completing `par` lanes. | two lanes both take one payload | not written — see below | discharged by construction, conditionally |
| IOR-4 | acceptance | A reused `Effect` value performs its effect on each use, in order (§10.8.1 covers every IO value). | the effect runs once; the second force faults or reads released memory | e2e `--run`, `test`: `tests/spec_10_io.rs::run_mode_reused_effect_performs_its_effect_on_each_force`, control `run_mode_fresh_effect_per_force_performs_its_effect_control` — [cell](#ior-4--permanent-regression-cell) | green with the approved `Effect` correction; observed RED on the dispatch fault first |
| IOR-5 | safety fence | A `bind` node returned from a scope that owns a heap binding is released with its tree: the `let`-bound forced platform `Pure` balances against its inline twin. | the scope's result keeps one reference nothing releases, stranding the whole IO tree | e2e marginal pair, `test` — [intake below](#scope-result-bind-leak--intake); correction evidence [here](#ior-5-correction--evidence-delta) | both cells green at marginal 0 on the corrected build; observed RED first at +4 (trigger) and +3 (mechanism control) |
| IOR-6 | safety fence | An `Effect` node discarded unforced releases its thunk and the thunk's captures. | the node-owned thunk is never destroyed, or is destroyed by a force and again at teardown | e2e marginal pair, `test` — [fence below](#effect-correction--lifetime-and-reuse-fence) | green at marginal 0 on the corrected build; proven to detect by the one-off `Effect`-row mutant (+1) — [IOR-6 sentinel](#ior-6--capture-release-sentinel) |

**Why IOR-2 is an e2e cell and not only `dev`'s unit.** The retain is a source
property, not a structural one: a force that omits `rc_inc`, or keeps the move
behind a freshness or count test, compiles and passes IOR-1 and every
single-force program. `dev`'s unit sees it at the seam, but is written from the
implementer's own model of which forces alias; IOR-2 reaches the seam through
the compiler's real aliasing of a `let`-bound IO value. It costs one cell and its
twin on an existing harness. Its detection does not rest on its own pre-fix red
(that red is the refusal): it rests on the marginal harness's capability fence
(`tests/marginal_harness_capability.rs`, one-block resolution) for the leak
direction and the proven A1 stale-inc/dec seam checks for the double release.

**Why IOR-3 is not written.** Under retain-on-force no word of a published
`Pure` node is written, so lane contention on the witness has no code path. What
two lanes share is the payload's count, moved only by the atomic `rc_inc` and
release every heap value already uses and the `concurrency_*` corpus already
exercises. This prevention is structural only if the as-built change deletes
`swap_pure_payload_to_claimed` and the `Claimed` decode, and adds no
post-publication write and no count- or freshness-directed move. `review`
confirms those four facts at source; if any fails, IOR-3 returns to `qa`. A
two-lane e2e cell would also be a weak instrument: scheduling decides whether
both lanes force, as the `race` probes showed. S121 cells 2 and 3 stay credited
to their existing equivalents.

No e2e cell covers a reused `Bind`: it has no force-time write and reaches the
same leaves; the shared-parent fresh-`Bind` module pair already carries its
ownership.

### Retired with the claim

Retain-on-force removed the one transfer that A6 and the claim observers
refereed, so they retired in the correcting change-set. Their obligations moved:

| Obligation | Carried by |
|---|---|
| a payload leaving through the shallow last-reference release has exactly one owner | teardown discharging `Owned(glue)` under both dispositions — `dev` units T1–T2 — and IOR-2 |
| a second successful transfer of one node is reported | no transfer remains; a double release is caught by the A1 seam checks and marginal balance |
| the claimed state is visible before any later release | nothing is written after construction |

Unchanged and required green: the Q3 public aggregate and its controls, the
shared- and unique-parent fresh-`Bind` pair, the `Select`-loser release unit,
the `platform_pure_string_*` cells and the healthy `concurrency_*` corpus.
Error-abort, `Select`-loser and cancelled-frame paths need no new cell: the
consumer holds the same one reference it held before (minted now, moved then),
and the only new obligation — the node's own reference — is T1–T2's.

### `dev` module evidence (intrinsics force and teardown seams)

Red first against the current seam, on the existing intrinsics `io` and `drop`
test-module fixtures and the `alloc` ledger:

- T1 — an `Owned(glue)` `Pure` released through the shallow last-ref path after
  one force: payload released exactly once, balanced. Replaces A6's planted leg.
- T2 — the same node never forced, and forced once then released structurally:
  balanced each way.
- T3 — one `Owned(glue)` node with a second owner forced twice: each force
  returns a live value the consumer releases; the payload stays live for the
  node; final teardown balances. Scalar witness once.
- T4 — `Owned(glue)` over a bare nullary-tag payload: no count is touched.
- One further unit per payload category for which `design`'s source analysis
  finds `rc_inc` is not the exact inverse of `drop<T>` (`arch` names `IVar` as
  the candidate); none if the analysis finds none. No category matrix.

T1–T4 and a scalar T3 twin are landed in
`crates/cranelisp-intrinsics/src/io/tests.rs`, where the private force seam is
reachable; each was observed RED on the seam without the retain
(`.local/s122-io-reuse-dev-red-log.txt`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

Completion: IOR-1 flips and IOR-2's exit legs pass in the change-set carrying
the correction; IOR-C and the unchanged set stay green; the retirements above
land in that change-set; the full `cargo nextest run --no-fail-fast` shows no
RED that does not trace to an open defect. IOR-2's balance leg completed with
IOR-5. If the correction touches codegen or the result root, IOR-1 is also entered
once at the REPL; otherwise one mode suffices and `--link` is a stated limit. No
test may pin `Pure node forced more than once` as an outcome of a legal program.
The cost measurement `arch` asks for is `design`'s, order of magnitude only, and
is not acceptance evidence.

#### Reserved witness — review R1 allocation

`1` has no producer: the claim swap that wrote it is deleted, the backend stamp
cell pins that no emitter writes it, and no artifact carries it. A witness-`1`
node therefore reaches teardown only through a future emitter or a corrupted
word. What is worth evidence is the decode, because `glue => Owned(glue)` is a
catch-all: dropping the `1` arm compiles, keeps every current test green, and
turns the word into a call to address 1. The gated report is a new instrument,
so its detection proof belongs to the introducing change-set (root `AGENTS.md`
§Assurance).

Conditional on `design` (intrinsics) retaining `Reserved`. If `design` retires
the variant instead, the arm, the "never a call target" sentence and both cells
go together and nothing replaces them: `1` is then no more special than any
other corrupt word, and that narrowing is truthful.

| ID | Class | Condition | Plausible wrong outcome | Layer, owner |
|---|---|---|---|---|
| R1-a | safety fence | Ungated structural teardown of a `Pure` node with witness `1`, whose field 0 holds a live string the node does not own, deallocates exactly the node and leaves the string live. | `1` decodes as `Owned` and is called (the process faults); or field 0 is discharged as if owned | `dev` (intrinsics) unit in `drop/tests.rs`, on the scalar-node fixture pattern beside it |
| R1-b | maintenance check | The same node torn down with `CRANELISP_RC_DEC_CHECK` armed hard-fails with the seam banner and `reserved Pure payload witness`. | the report never fires, or fires for another reason | `dev` (intrinsics): one more leg and child arm on `drop::tests::unknown_tags_hard_fail_under_the_diagnostic_gate` |

- R1-a is also R1-b's silent leg and the decode's witness; no separate `decode`
  unit, no second disposition (one dispatcher, one arm) and no force cell.
  Force never calls the witness; a `1` misread there retains a payload once —
  a leak, not a wild call — and R1-a already fails on that misdecode.
- R1-a's red is observed once by deleting the `1` arm locally; R1-b's by
  observing the child pass ungated. Record both; no standing mutation run.
- Force staying silent on `Reserved` needs no evidence: a forced node still
  reaches teardown, which reports. If `design` rules that force must report,
  the condition returns to `qa`.
- The four IOR-3 source facts get no standing guard: a reintroduced
  post-publication write needs a deliberate new `AtomicI64` or `write` site in a
  reviewed crate, and IOR-2 plus T1–T3 fail on its ownership consequences.

**Advisories, resolved in the same source visit as E-T1–E-T3.** A1: `// defect:`
marks a repro born from a defect, which here is IOR-1 and IOR-2 under `tests/`;
T1–T4 and the scalar twin are module evidence of the correction and name a locus
that is now cured, so `dev` removes those lines and keeps the `// spec:` cites.
The notation is not extended to the module tier. A2 (commentary weight, inline
`force_once`) and A3 (rename `PurePayloadState` / `PURE_STATE_OFFSET` to witness
vocabulary) change no condition and need no evidence beyond the crate gate. One
finding-scoped re-review covers R1-a and R1-b only.

### `Effect` and `Launch` probes — diagnostic, separate from the `Pure` defect

Class: diagnostic observer. The probes decide whether `Effect` or `Launch` reuse
enters scope as new defect intake. They do not gate the `Pure` correction, and
no protective claim or other fix is allocated on their account before a result
and its approval. `test` runs them sequentially against the HEAD debug binary in
its own scratch directory (`sprints/METHOD.md` probe hygiene), uncommitted, one
run per source, ten-second timeout, recording exit status or signal, stdout and
stderr verbatim.

| Probe | Subject | Control — differs only by | Conforming observation |
|---|---|---|---|
| P-E | one platform effect value bound by `let` and forced twice in sequence (`bind e (fn [_] e)`), using the effect the neighbouring `spec_10_io` effect cells use | the continuation constructs the effect afresh | the effect's output twice, in order; same exit as the control |
| P-L | an existing `concurrency_*` launch-and-continue source whose launching IO value is `let`-bound and forced twice | the second force builds the value afresh | the control's output and exit |

P-L runs only if such a source is a one-token change to an existing cell;
otherwise `test` reports it not constructed. A clean-looking P-E does not clear
the hazard `arch` reads at source — a second `Box::from_raw` can pass unobserved
— so a conforming result is reported as inconclusive for memory safety, not as
green. Results return to `qa`. A non-conforming subject becomes a permanent
failing, unignored, spec-traced repro with its control (IOR-4 for `Effect`), and
`arch` scopes the correction, including any public-API proposal to the user.
`EffectPoll` stays unprobed until `arch` asks.

**Results** (`.local/s122-io-reuse-test-heap-probes.txt`, HEAD `48d6e713` plus <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
the working tree, one run each). P-L was not constructed: no `concurrency_*`
source `let`-binds its launching value.

| P-E source (`main` body) | Exit | stdout | stderr |
|---|---|---|---|
| control `(let [e (print "p-e")] (bind e (fn [_] (print "p-e"))))` | 0 | `p-e` twice | — |
| subject `(let [e (print "p-e")] (bind e (fn [_] e)))` | 1 | `p-e` once | ``platform fn `platform.stdio/print` dispatch failed: segmentation fault`` |

#### `Effect` reuse — intake

- **Accepted as a defect**, separate from the `Pure` refusal: §10.8.1 makes the
  subject legal; it lost one effect and took a hardware fault. The `Pure`
  defect is a deliberate guard refusing; this one has no guard.
- **Confirmed by the control:** the fault follows the second force of one
  `Effect` node. A parse, import, platform-load or `print` fault is excluded.
- **Mechanism.** At the defect's source
  `cranelisp-platform::call_effect_thunk` rebuilt and consumed
  `Box<Box<dyn FnOnce>>` from node field 0, and
  `io.rs::force_effect_node` neither wrote that field nor refused a second
  force, so a second force re-boxed a released thunk. The named refuter — the
  fault persisting with a re-callable thunk — did not occur: IOR-4 flipped on
  the borrowing `call_effect_thunk`, so the attribution stands.
- **Entered** at the consume-once thunk contract (`call_effect_thunk` rustdoc,
  `total-concreteness.md` §3.4), which the 2026-09-21 ruling now contradicts.
  The contract is `cranelisp-platform` public API and ABI; the user approved
  `arch`'s exact `Effect` delta on 2026-09-21 (`total-concreteness.md` §3.4).
  The `Pure` correction does not cure it.
- The guard turned the fault into exit 1; without the `sigsetjmp` recovery the
  same program is a process crash. One run: determinism is unmeasured.

#### IOR-4 — permanent regression cell

In `tests/spec_10_io.rs` beside IOR-1/IOR-C, on the `sequential_class_program`
spawn shape.

- Subject `run_mode_reused_effect_performs_its_effect_on_each_force` and control
  `run_mode_fresh_effect_per_force_performs_its_effect_control`: the two P-E
  sources unchanged, `--run --no-cache`.
- Both assert exit 0 and stdout exactly `p-e` twice. Neither matches the fault
  text or the signal: the fault is one face of undefined behaviour, not the
  condition.
- `// spec: spec/10-io.md §10.8.1`; subject carries
  `// defect: class=uaf locus=crates/cranelisp-platform/src/lib.rs::call_effect_thunk found=S122 owner=/dev`,
  closed with its `fixed=` stamp under
  [integration state](#io-correction--adequacy-and-integration-state).
- No balance assertion: the subject's literal is last owned by the DLL capture,
  which the ledger cannot see
  ([instrument limit](#ior-6--capture-release-sentinel)). Forced-node
  destruction rests on E-T2 and E-T3.
- Its lifetime fence is [below](#effect-correction--lifetime-and-reuse-fence).

#### Abort-path leak — source-only intake, unconfirmed

`design` (intrinsics) reads `io.rs`'s runtime-error / dispatch-fault return as
disarming the frame without releasing a fresh `current` or the un-popped fresh
continuations
([trampoline ownership transitions](../../design/intrinsics/ownership-and-disposal.md#7-trampoline-ownership-transitions)).
`qa` opened the site: it
disarms and returns; `TrampolineFrame`'s own rustdoc calls that exit "already
balanced", so the two source readings disagree. No leak is measured and no
repro exists; it is a hypothesis, independent of node kind and of the `Pure`
correction, which changes only what a leaked forced `Pure` holds. No cell, fix
or fence is allocated. Confirming it takes one marginal pair differing only in
whether a fresh node is in flight at an abort; `qa` allocates that when `sprint`
schedules the intake.

#### `Effect` correction — lifetime and reuse fence

Authority: the approved delta — `Fn() -> CL + Send + Sync + 'static`
constructors, a borrowing `call_effect_thunk`, `drop_effect_thunk` called once
by node teardown under both dispositions, ABI 11. One owner, one discharge.

| Condition | Plausible wrong outcome | Layer, owner |
|---|---|---|
| IOR-4: reuse performs the effect on each force | second force faults or is lost | e2e, `test` — flips RED→GREEN in the correcting change-set |
| IOR-6: an unforced, discarded `Effect` releases its thunk and captures | teardown row missing under one disposition, so thunk and captured `CLOwned` strand | e2e marginal pair, `test` — subject and control in [IOR-6 sentinel](#ior-6--capture-release-sentinel) |
| E-T1: node released unforced destroys the thunk once | as IOR-6, at the seam | `dev` (intrinsics) unit, drop-counting capture; RED first on the current empty `Effect` field row |
| E-T2: node with a second owner forced twice, then released: two calls, one destruction, after the last call | force still frees the box; destruction doubled; destruction before a later call | `dev` (intrinsics) unit on the new seam. Not run against the current seam — it is undefined behaviour in-process; its pre-fix red is IOR-4's |
| E-T3: shallow last-reference release after a force destroys the thunk once | the `SpineTransferred` disposition omits the row | `dev` (intrinsics) unit |
| E-P1: a capture whose destructor panics does not unwind out of `drop_effect_thunk` | unwind across the `extern` boundary aborts the host | `dev` (platform) unit |

- `Send + Sync` is structural: a violating closure does not compile. Its
  evidence is the workspace build of every in-tree platform DLL plus the
  generated `public-api.txt` lines, which the executing baseline guard then pins
  against removal. No compile-fail test and no two-lane e2e cell: scheduling
  decides whether both lanes force, as for IOR-3.
- The two `ABI_VERSION` literal pins in `tests/concurrency_poll_edge_guards.rs` <!-- doc-check: literal reason="Test retired at S128; this record is dated" -->
  and the adjacent-pair message in
  `tests/platform_errors.rs::platform_abi_version_mismatch_e2e` read 11 <!-- doc-check: literal reason="Test retired at S128; this record is dated" -->
  (maintenance check).
- **Trampoline-driven discharge gets no further cell** (intrinsics review
  advisory). `feed_continuation` releases a fresh `current` through one
  tag-blind `dec_shallow_io` call. E-T3 observes that function discharging an
  `Effect` once, and every green e2e balance cell that forces a fresh node
  observes the call being made. A counting trampoline cell fails only where
  one of those already fails.
- The host-side thunk box is outside the allocation ledger; e2e sees its
  destruction only through a captured counted value.

##### IOR-6 — capture-release sentinel

- **Instrument limit.** `RcStats` and `AllocParity` read the host allocator's
  counters in `cranelisp-intrinsics`. A platform DLL's last release —
  `CLOwned` drop → `CLHeap::dec_rc` — frees with `std::alloc::dealloc` and
  reaches neither. A counted block whose last owner is a DLL capture reads +1
  whether the DLL frees it or strands it.
- **Consequence.** The first subject, `(let [_ (print "p-e")] (Pure 0))`, made
  the thunk the literal's only owner. It measured +1 before and after the
  teardown correction; the traced run counts the `Effect` and `Pure` node frees
  and no free of the string. That +1 is not evidence of a product leak, and
  production is not changed to satisfy it. That the DLL-side free happens is a
  source argument, not a measurement.
- **Fixture property.** The captured value has a second, host-held owner that
  outlives the discard, so the host performs the last release:
  control `(let [s "p-e" n 0] (Pure (add-i64 n (str-len s))))`, subject the same
  with `n (let [_ (print s)] 0)`. Exits equal and non-zero, stdout empty,
  `pair.allocs() > 0`, `CRANELISP_RC_DEC_CHECK` armed, `assert_balanced`.
  `test` may respell with free-standing primitives; the property is what binds.
- **Discrimination.** A stranded capture pins the string's count at 1 after the
  host's release: +1. A doubled destruction releases it early, so the later
  `str-len` and host release meet a freed block under the armed seam check.
- **Detection — proven.** `dev`(intrinsics) retargeted the `Effect` field row
  at the empty field set once and restored it byte-exactly. Under the mutant:
  control 2/2, subject 3/2, marginal +1, failing at `assert_balanced`, both
  exits still 3. Restored: subject 3/3, marginal 0. No standing mutation run.
- **Classification.** Safety fence on the composed path (real DLL constructor,
  real teardown, `CLOwned` capture). E-T1–E-T3 remain the seam evidence. The
  `// defect:` tag on the first subject is withdrawn, not retagged: its red was
  the instrument's.
- A non-zero marginal on the corrected build returns to `qa`; `test` does not
  adapt the subject to reach zero.
- **Limit carried.** Any program whose DLL capture is a block's last owner —
  for example a forced `(print "literal")` — reads as a leak under both
  instruments. Diagnostic-observer limit; no ledger or allocator change is
  allocated, and none is authorized by the approved `Effect` delta.

##### Discharge-panic containment (platform review R1)

- **Grade.** Asserted with a named falsifier. E-P1 measures the catch in
  process; nothing measures it across a real `cdylib` boundary.
- **Falsifier.** A DLL-built `Effect` whose capture's destructor panics, torn
  down by the host, aborts the process instead of completing.
- **Decision: bounded residual, no fixture now.** In-tree captures are `i64`
  and `CLOwned`; neither destructor can panic. The uncontained outcome is an
  abort, not corruption. The containment is lost if the holder moves out of
  the generic constructor; that compiles and keeps E-P1 green, which is why
  the grade is asserted and not structural.
- **Trigger.** The first in-tree capture with a fallible destructor, or a
  change to where the holder is constructed, allocates one extern on the
  existing `platforms/boom` fixture plus one `tests/platform_errors.rs` cell.
  A new `cdylib` is not warranted.

#### Scope-result `bind` leak — intake

Accepted as a defect: a legal program strands its IO tree. Measured by `dev`
(`.local/s122-io-reuse-dev-scratch/`, one `--run` each, allocation counts from <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`CRANELISP_RC_STATS`), all on the `platform_pure_program` preamble:

| `main` body | allocs / deallocs |
|---|---|
| `(bind (pure-string) (fn [s] (Pure …)))` | 6 / 6 |
| `(let [p (pure-string)] (bind p (fn [s] (Pure …))))` | 6 / 2 |
| `(let [p (pure-int)] (bind p (fn [_] (Pure 17))))` | 4 / 1 |
| `(bind (Pure 0) (fn [_] (bind (pure-string) (fn [s] (Pure …)))))` | 9 / 9 |
| IOR-2 control | 11 / 3 |
| IOR-2 subject | 9 / 3 |

- **Confirmed by control:** the leak follows `let`-binding the operand (rows 1
  and 2 differ in that alone) and does not need a heap payload (row 3).
- **Mechanism — observed at its seam ([C0](#ior-5-correction--evidence-delta)).**
  Not the binding's own release: that strands `p` and its payload only, and rows 2 and 3 strand the
  `bind` node and its closure as well. One reading fits all six counts: a
  `bind` node that is the result of a scope owning a heap binding takes the
  protective retain in
  `protect_return_value` in `crates/cranelisp-backend/src/compiler/rc_emission.rs` (deleted in S123)
  (a builtin call is not an independent result there), and no release balances
  it. Row 4's closure parameter is an `Int`, so no retain; IOR-2's continuation
  parameter is a `String`, so the inner `bind` strands four nodes in the control
  and two in the subject — the −2. The pre-fix CLIF of `let1` carries an
  `atomic_rmw add` on the new Bind node's RC word and `sib` carries none; the
  corrected build's CLIF differs by exactly those three lines.
- **Unmeasured:** a build without the `Pure` correction; balance under `--link`
  and the REPL (value only: the IOR-1 subject returned 7 in all three modes); a
  non-IO heap binding; a `select`, `race` or `sleep` result publicly.
- **Coverage attribution:** every IO balance cell either ends its scope in a
  fresh `Pure` or holds no heap binding beside its `bind`, and IOR-2 assumed two
  healthy children without a cell establishing it.
- The `Pure` correction is intrinsics-only and changes what a stranded forced
  node holds, not whether it is stranded; the backend correction is
  [below](#ior-5-correction--evidence-delta).

Landed by `test` in `tests/spec_10_io.rs` beside the `platform_pure_string_*`
cells, `MarginalPair` over `platform_pure_program`, each observed once:

| Cell | Control allocs/deallocs | Subject | Residual |
|---|---|---|---|
| `platform_pure_let_bound_bind_operand_balances` — rows 1 and 2 above | 6/6 | 6/2 | +4 |
| `platform_pure_unused_heap_binding_beside_bind_balances` — control `(bind (pure-int) (fn [_] (Pure 17)))`, subject the same inside `(let [q (pure-int)] …)` | 4/4 | 5/2 | +3 |

- The table records the pre-fix observation; both read 0 on the corrected
  build. Both exit 17 on both children. The +3 fits node, inner node and
  closure; that breakdown was not traced.
- Both cells and IOR-2 carry
  `// defect: class=rc-miscount locus=crates/cranelisp-backend/src/compiler/rc_emission.rs::protect_return_value found=S122 owner=/dev`; <!-- doc-check: literal reason="Quoted defect-line locus token; a locus records where the defect lived" -->
  C0 confirmed the locus; all three are closed with `fixed=S122/57253cf2`. The
  requirement they fence is `spec/12-runtime.md` §12.3.1, which the IOR-5 cells
  now cite; IOR-2 cites `spec/10-io.md` §10.8.1 for its value legs and the runtime release requirement
  for its balance leg. The cancellation coverage band claims nothing from
  them.
- Do not re-axis IOR-2 or any sibling to avoid the shape.

#### IOR-5 correction — evidence delta

Authority: `design/backend/s122-closure.md` §8 — a closed backend-private
classification of the four IO-combinator `BuiltinFn` carriers (`bind`, `select`,
`race`, `sleep`), read by the spark exclusion, the interceptors and the `Apply`
arm of `value_provenance_with_calls`, which maps each to `Fresh`. No public-API,
ABI or schema change. `design` confirmed the structure at source
(`call_returns_owned_reference` answers `Some(_) => false`, so the result was
`OwnedTemporary` and took the protect); C0 observed the emitted retain.

| # | Condition | Plausible wrong outcome | Layer, owner |
|---|---|---|---|
| C0 | Before any edit, the pre-fix CLIF of `let1.cl`'s `main` shows an `atomic_rmw add` on the new Bind node's RC word that no release balances; `sib.cl`'s shows none. | the counts fit a different mechanism and the correction cures nothing or something else | `dev` (backend), one `CRANELISP_CODEGEN_DUMP` run per source from `.local/s122-io-reuse-dev-scratch/`, stderr kept. No such retain: stop, return to `qa`. This observation retires "provisional" on the locus | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| C1 | Each of the four carriers, as a scope result, classifies `Fresh`; the IOR-5 shape's CLIF carries no retain on the Bind node's RC word. | one carrier omitted; the classification lands but a second reader still names the spelling | module, `dev`: `compiler/apply/io_combinator_freshness_tests.rs`, pure tier and CLIF tier, both observed RED before the fix |
| C2 | Narrowing holds: `(let [p io] (if c (bind p k) p))` stays `NotOwnedHere`; a `vec-get` builtin stays `OwnedTemporary`; a `bind`-spelled `Apply` without the carrier is not `Fresh`. | `Fresh` granted to a join, to every builtin, or by spelling — the binding arm's node is freed at scope exit and then forced | module, `dev`, same file, pure tier. Green before and after; this is the control that makes C1's red discriminating |
| C3 | The two IOR-5 cells and IOR-2's balance leg read zero on the corrected build; `sib`, `nested` and every IO balance cell stay green; no `CRANELISP_RC_DEC_CHECK` trip, double release or exit change. | the elision fires on the module fixture and not on the public shape; or it over-releases | existing e2e cells, unchanged. IOR-2 is a prediction: if it stays RED after the IOR-5 cells flip, its −2 has a second cause and returns to `qa` as new intake |

**The suggested public borrowed-result negative is not allocated.** Its wrong
outcome is C2's. The join is `ValueProvenance::join`, a `max` this correction
does not touch, already pinned for a `Fresh` arm beside a binding arm
(the `fn_compiler.rs` unit row `one_non_fresh_arm_makes_the_join_non_fresh_neg`, deleted in S123); the only
new fact is which `Apply` nodes are `Fresh`, and C2 observes that and the
verdict at its own seam. An e2e twin would be green before and after and could
fail only where C2 already fails.

**C2 carries no CLIF leg of its own** (backend review R1). Emission reads the
verdict through one gate, `body_has_independent_result`, over the same walk C2
calls. Both sides of that gate are already pinned in CLIF: a borrowed join
keeps the protect
(the unit row `mixed_callable_and_scope_binding_return_keeps_protection`, deleted in S123)
and C1's `Fresh` result loses it. The only fact this correction adds to the
join is its verdict, which C2 observes. A CLIF twin would fail only where one
of those three fails.

**Modes.** Shared codegen changes, so every mode takes the elision. The final
full `cargo nextest run --no-fail-fast` already carries the REPL and `--link`
`bind` cells and is the standing mode evidence. Added once, uncommitted, by
`dev` on the corrected build: the IOR-1 subject — itself a heap-binding scope
returning `bind`, needing no platform preamble — entered at the REPL and built
with `--link`, seam checks armed where the mode honours them. Expected 7 each.
Diagnostic observer; a wrong value, fault or check trip is a refuter and returns
to `qa`. No per-mode balance cell: nothing in the correction is mode-conditional.

**CLIF goldens** (maintenance check). A golden may change only where a
heap-binding scope returns one of the four carriers, and only by losing the
protect retain. `dev` re-baselines those with that attribution; any other golden
difference is a refuter.

Completion: met. C0 recorded before the edit; C1 red then green; C2 green on
both builds; C3 zero on the full run; the three mode entries returned 7; no
golden changed.

**Residual intake — not accepted semantics, nothing allocated.**

- *Joined fresh arm.* A join with a fresh-combinator arm and a binding arm keeps
  the protect, so it still leaks when the fresh arm is taken. Read at source by
  `design`; unmeasured. The leak is a defect, not a sanctioned cost of the
  conservative join; per-arm protection needs its own design.
- *Unmeasured neighbours.* An extern string primitive
  (`(let [a (int-to-string 1)] (int-to-string 2))`) or a platform call
  (`(let [q (pure-int)] (pure-int))`) returned from a heap-binding scope may
  share the class. Neither is confirmed, and each needs its owner's result
  contract before a probe means anything. No probe is run on their account now.

`qa` allocates a marginal pair for either when `sprint` schedules the intake.

**Limits.** One observation per source and one binary; public cells run under
`--run` only. Concurrent reuse is argued from construction, not measured.
`Launch` and `EffectPoll` reuse are unobserved, as is reuse of a `Bind`, `Par`
or `Select` node as such; the §10.8.1 band names `Pure` and `Effect` and no
more.

#### IO correction — adequacy and integration state

- **Evidence: adequate** for the approved reusable-`Pure`, `Effect` ABI-11 and
  IOR-5 corrections. One full `cargo nextest run --no-fail-fast` on the
  integrated tree: 6011 run, 6010 passed, 1 failed, 1 skipped. The failure is
  `citation_drift::project_documents_conform_to_the_checked_in_declaration`, a
  maintenance check on project documents that gates no IO condition; the skip
  is the `#[ignore]`d contention benchmark in `tests/concurrency_spark.rs`.
- **User gate, closed (2026-09-21).** The generated
  `crates/cranelisp-platform/public-api.txt` diff matches the approved delta
  under independent review. The user confirmed that exact generated diff.
- **Integration, complete.** The corrections are in checkpoint `57253cf2`.
  The `// defect:` tags on IOR-1, IOR-2, IOR-4 and both IOR-5 cells carry
  `fixed=S122/57253cf2`, and no "Attribution provisional" line remains. A RED
  on any of those cells is a regression and returns to `qa`. The ABI guard is
  `tests/concurrency_poll_edge_guards.rs::poll_capacity_rides_node_convention_and_abi_is_v12`. <!-- doc-check: literal reason="Test retired at S128; this record is dated" -->
  The stamp and rename pass changed no assertion and is itself uncommitted.
- **IOR-6 trace, confirmed.** The cell cites `spec/12-runtime.md` §12.3.1 for
  the release and `spec/10-io.md` §10.8 for the unforced effect performing
  nothing, which it observes as empty stdout. Both match what the cell
  observes; no owner correction is needed.
- **Residuals carried to close:** the ledger's blindness to DLL-side frees
  ([limit](#ior-6--capture-release-sentinel)); asserted discharge-panic
  containment ([grade](#discharge-panic-containment-platform-review-r1)); and
  the open intakes — the severed join and cross-lane no-overlap that
  `design/intrinsics` grades asserted, the
  [abort-path leak](#abort-path-leak--source-only-intake-unconfirmed), the
  joined fresh arm and the unmeasured neighbours above. Each stays an
  unconfirmed or uncorrected defect hypothesis, not accepted semantics.

## Retired-audit evidence reads — frontend S113 R1/R7, backend S110 R2

Source read only; nothing executed. Green state rests on the integrated run
recorded [above](#io-correction--adequacy-and-integration-state). The
assessments are in Git at `57253cf2`: the frontend S113 and backend S110
reports.

- **Frontend R1 — discharged.** The class is closed by construction and by
  cells, not only at the originally pinned sites.
  - *Ascribed axis, structural:* the reader folds `:Type form` into one
    `Sexp::Annotated` node and `build_expr` builds it, so no expression
    position can drop an ascription by calling `build_expr` directly.
  - *Trailing axis:* `build_let`, `build_impl_method` and `build_trace` route
    through `build_body_to_end`; `build_method_sig` rejects anything after its
    one trailing form. Cells in
    `crates/cranelisp-frontend/src/ast_builder/tests.rs::track_d_wd1`:
    `let_body_ascription_builds`, `let_body_trailing_form_rejected`,
    `trace_operand_ascription_builds`, `trace_trailing_form_rejected`,
    `impl_method_body_ascription_and_trailing`,
    `trait_default_body_ascription_and_trailing`,
    `deftype_ctor_trailing_form_after_field_bracket_rejected`. Each carries its
    bare or accepting twin.
  - *Head parser × {case, arm}:* both `build_type_head` arms enforce the
    uppercase rule and parameters enforce lowercase. Limit: the bare arm's
    lowercase reject (`(deftype point …)`) is a match guard whose only
    fallthrough is an error arm, and no cell names it; the audit's hole was the
    list arm. One negative assertion closes it and rides ACT-0968 as an
    advisory rider, not a dispatch of its own. Cells:
    `deftype_parenthesized_head_lowercase_rejected_uppercase_twin_accepts`,
    `deftype_uppercase_type_param_rejected` (unit);
    `tests/w3_enforcement_fences.rs::deftype_lowercase_parenthesized_head_rejected_neg`
    and the four cells of `tests/type_param_case_m2_0676.rs` (e2e, `deftype`
    and `deftrait`, each with an accepting twin).
- **Frontend R7 — discharged.** The user ruled 2026-07-20 that `: Int` ≡ `:Int`
  is tolerated and dangling qualifiers error; `tests/ra_annotation_qualifier_0682.rs`
  pins both space-tolerance positives, the `:foo/`, `:a.b/`, `foo/`, `/bar` and
  non-type-bound-form rejects, and the bare-`/` division fence.
  `consume_dotted_module_path` exists once in `reader.rs` with the symbol and
  annotation paths as its two callers.
- **Backend R2 — discharged.** KC-N1/N2 (call) and KC-N3–N5 with the KC-N6
  fence (value) assert their message families. The pattern seam's two miss
  arms are asserted since S124:
  `match_codegen.rs::a_constructor_pattern_with_no_carrier_is_a_codegen_error`
  (carrier absent) and
  `context/keyed_read_hardening_tests.rs::a_missed_pattern_constructor_key_is_an_error_not_no_fields`
  (key absent from the tables). Each asserts a located codegen error naming
  the constructor, beside a compiling control. No e2e: a well-formed program
  cannot reach either arm.

## Startup recovery and failed-source retention — evidence delta (2026-09-22)

**Superseded (2026-10-01).** §15.2.3 no longer retains failed source or
admits repair at the prompt; the
[session-lock delta](#session-lock-quit-status-and---test-environment--evidence-delta-2026-10-01)
governs. The failed-form carrier and the unit cells named below were removed
with it; their names are kept as the record of what was evidenced then.

Authority: [session persistence](../../repl/spec/15-session-persistence.md)
§15.2.3 (restored by user ruling), §15.1's retention exception and the
[redefinition](../../repl/spec/18-redefinition.md) §18.8 exception clause;
their bands are restored below. The `dev`-owned unit cells that trace to
§15.2.3 (`append_failed_forms_reemits_verbatim_and_is_noop_when_empty` in
`lifecycle.rs`, `reload_success_drops_failed_forms_and_error_block` in
`persistent_worker_tests.rs`
and `…::reset_command_retains_failed_forms_and_their_error_block`) neither
drive a real startup nor read the regenerated file back. Three `test`-owned
solution cells sit at the end of `tests/repl_persist.rs`
(executed evidence below): fresh tmpdir, `PreludeVariant::PrimitivesOnly`,
backing file seeded with `.user(…)` before the REPL starts. Refusal and report
are asserted by substring (neither text is spec-pinned) and every value by its
exact envelope.

| Condition / class | Plausible wrong outcome | Lowest discriminating observation |
|---|---|---|
| R1 A — a persisted file with one good definition and one definition referencing an undefined name reaches a `user>` prompt and reports the load error. §15.2.3 requires that a report exists; it prescribes neither the report's format nor that it names the file or symbol. | Exit before the prompt (the closed 0489 lockout), or a silent load with no report. | Cell A, session 1: seeded broken file, `assert_ok`, prompt present, report present. Detect the report by the substring the implementation emits today (`[errors: user.cl]`, then rendered by `render_startup_error_report` in `lifecycle.rs`) and mark that substring implementation-specific in the cell: a format change updates the cell, it is not a spec violation. |
| R2 A+Neg — while blocked, an ordinary expression is refused; the good definition's value is not produced for that turn. | The expression evaluates; the block is decorative. | Cell A: `(good 1)` before repair yields a refusal line and no `:primitives/Int` envelope for that turn. |
| R3 A — a definition turn redefining the broken name is accepted and clears the block; the repaired name and the good name then evaluate. | The definition is refused, or the block outlives the repair. | Cell A, same session: `(defn broken [] 2)`, then `(broken)` → `:primitives/Int 2`, `(good 1)` → its value, no further refusal. |
| R4 A+Neg — after a broken-file restart, a successful definition of a *different* name regenerates the backing file with the broken form's text still present verbatim. | The user's example: the broken definition disappears on the next save. | Cell B, session 1: `(defn other [] 3)` then EOF; `read_tmp("user.cl")` contains the seeded broken form text exactly once and `defn other`. |
| R5 A (control for R4) — a successful same-name definition replaces the broken text. | Retention never releases; both texts persist, or the file holds the old text. | Cell B, session 2 in the same directory: `(defn broken [] 2)` then EOF; the file holds the new body once and the broken text not at all; a session 3 `(broken)` → `2` without any error report. |

Existing evidence to extend: `persist_defn_survives_restart_via_user_cl`
(restart shape), `persist_failed_import_not_written_to_backing_neg` (the §15.1
never-written rule for interactive failures, unchanged). Module evidence stays
dev-owned and is not re-allocated: `definition_and_structural_turns_pass_the_carve_out`
in `src/repl/mod.rs` (carve-out decision), the append_failed_forms tests in `src/session_v4/lifecycle.rs`
(verbatim re-emission) and `persistent_worker_tests::reload_success_drops_failed_forms_and_error_block`
(§14.6 reload authority, mixed with §15.2.3). The no-silent-drop and
repair-direction traces already cite §15.2.3 (`lifecycle.rs:1428, 2955`,
`persistent_worker_tests.rs:694`, `main.rs:310`, `eval.rs:205`). Distinct from
the requirement, and kept `dev`-owned as implementation-specific module risk
with no spec trace: the load report's exact layout and symbol naming
(`render_startup_error_report_names_symbols_and_errors`), which form heads
yield a repairable symbol (`defined_symbol_of_form_*`), and retained-form
ordering (`append_failed_forms_multiple_forms_each_own_block_in_order`). Those
three cells and the `defined_symbol_of_form_*` cells still cite the retired
`repl/spec.md §18.8` path; `dev` retargets them to the internal invariant, not
to §15.2.3, in its next `src/` visit.

### Executed evidence, intake and correction (2026-09-22)

Provenance. Discovery binary: HEAD `7b1220c7` plus a working tree whose `src/`
and `crates/` edits were comment-only citation retargets (diff inspected line
by line), so its production logic was HEAD's. Focused run `7da18da1` — 3 run,
2 passed, 1 failed (`.local/s122-persistence-run1.log`); both persistence <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
binaries — 43 run (`repl_persist` 37 = 34 pre-existing + 3 new;
`repl_persist_redefine` 6), 42 passed, 1 failed
(`.local/s122-persistence-run2.log`). Corrected binary: the same tree plus the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
two-file Binary/int change in `src/repl/mod.rs` (`Reset` arm) and
`src/session_v4/persistent_worker_tests.rs`; `.local/s122-reset-dev-result.md`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
No full-suite run in either state; the full run belongs to the integration
gate. The independent fresh-context review of the change
(`.local/s122-reset-review-result.md`) reports no blocking or required <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
finding against the correction; its two required items are the `test`
comment handoff and a citation repair made in this record.

| Cell (`tests/repl_persist.rs`) | Conditions | Result | Class and detection |
|---|---|---|---|
| A `persist_startup_load_failure_reaches_prompt_blocks_then_repairs` | R1, R2, R3 | GREEN on first execution; GREEN after the correction | Acceptance. Discriminates by construction: ≥5 prompt-split segments, refusal and no `:primitives/Int` envelope on turn 1, exact envelopes on turns 3–4, no refusal on turns 2–4. No RED leg exists — the behaviour predates the cell (S102 CS-0489) — and none is fabricated; detection of each wrong outcome is argued from the assertion, not observed. |
| B `persist_startup_failed_source_retained_until_same_name_repair_neg` | R4, R5 | GREEN on first execution; GREEN after the correction | Acceptance. The R4 assertion form (`matches(STARTUP_BROKEN).count() == 1` over the same seed) is **observed** to detect dropped failed source: cell C fired it on the discovery binary (`left: 0, right: 1`). R5's release, no-duplicate and clean-restart assertions have no observed RED leg. |
| C `persist_startup_failed_source_survives_reset_then_other_definition` | §15.2.3 "every later regeneration", across `/reset` | **RED → GREEN**: RED on the discovery binary (runs above), GREEN unchanged on the corrected binary (`.local/s122-reset-dev-green-e2e.log`, 43/43) | Acceptance of the retention clause and the repro of the defect below. Observed failure, not setup: exit 0, file regenerated (`defn other` present), seeded broken text absent. The cell was not edited between the two runs. | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

Cell C defect, attribution and correction. Trigger confirmed by control: cell
B session 1 has the same seed, prelude, defining turn and EOF without the
`/reset` turn and retains the text once. Mechanism observed at its own seam:
the pre-correction unit (replaced in place by
`reset_command_retains_failed_forms_and_their_error_block`) executed
`dispatch_command(ReplCommand::Reset)` and asserted `failed_forms` empty
afterwards (`self.failed_forms.clear()` in the `Reset` arm);
`regenerate_backing_file` appends retained text only from that map
(`src/session_v4/lifecycle.rs:1435–1436`), and the failed forms never enter the
live table, so nothing else carries them. The refuter — a correction leaving
`failed_forms` intact across `Reset` with cell C still RED — did not fire: the
correction removes only that clear and narrows `error_modules.clear()` to
`retain(|m| failed_forms.contains_key(m))`, and cell C flipped GREEN with no
edit. Owner Binary/int (`dev`, `src/`). Module evidence: the replacement unit
`reset_command_retains_failed_forms_and_their_error_block` observed RED for the
intended reason on the pre-correction arm (`left: []`, `right:
["(defn broken [] nope)"]`, `.local/s122-reset-dev-red.log`) and GREEN after <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
(`.local/s122-reset-dev-green-unit.log`, 7/7 with the reload/carve-out/append <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
siblings). Regression observation: `repl_watch`, `repl_redefinition`,
`repl_introspection`, `cache` 285/285 and the `repl::`/`persistent_worker`/
`lifecycle` units 107/107 (`.local/s122-reset-dev-regression.log`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`…-unit-modules.log`). Detection credit for cell C rests on this recorded
RED→GREEN pair; no post-green mutation is allocated.

Authority. Cell C is a defect under existing authority, and no ruling was
made: §15.2.3 binds every later regeneration until a successful definition
replaces the failed one, `/reset` is not a definition and has no clause in
`repl/spec/03-slash-commands.md` or elsewhere, and the user's retention ruling
carries no `/reset` exception. `/help`'s "Clear all state and reload prelude"
and [reset design](../../design/int/repl-lifecycle.md#2-reset-command) describe an unimplemented full reset and
are not requirement authority. The coupled face — the same arm lifting the
error block without the repair named by [startup recovery](../../repl/spec/15-session-persistence.md) — is now retained for modules
holding failed source and is pinned by the replacement unit only, and that
unit's membership assertion has no observed RED leg (its `failed_forms`
assertion fires first on the old arm) — reasoning-graded, recorded as such.
No e2e cell asserts it and none is allocated: the unit observes the exact
seam, and the public consequence is the retained text cell C already reads
back. One cheap strengthening is allocated to `test` with the comment
re-word: cell C asserts on its turn-1 segment that the `/reset` turn was
dispatched (the implementation's reply substring, marked
implementation-specific like the report/refusal substrings), so the guard
cannot go vacuous and pass on cell B's strength if `/reset` ever stops
dispatching.

`// defect:` class. `release-path-bypass` is added to the controlled
vocabulary in `tests/AGENTS.md`: retained state whose release the spec ties to
one named condition, discarded by an unrelated lifecycle action. The exact
test-side line for cell C is in `.local/s122-reset-qa-close-result.md`; <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`test` applies it and re-words the cell's comment to past tense.

Limits and dispositions:

- `tests/repl_persist_redefine.rs::rejected_change_does_not_write_an_incoherent_backing_file`
  validates a *coherent* restart (session 1's redefinition is rejected, so the
  file never breaks); its FIXME 0489 banner is retired and its trace points to
  §15.6 and §15.2. Its `does_not_contain("has errors")` is a real negative
  (the live refusal line). It is not §15.2.3 evidence and must not be cited as
  such.
- The implementation refuses expressions for every module while any module is
  blocked; §15.2.3 speaks of the affected module. All cells use one module,
  so they do not decide that scope. Naming the broken symbol in the report and
  retained-form ordering are unspecified and are not asserted beyond R1's
  file-naming report line. Cells run in non-TTY piped mode only. Cell C does
  not exercise `/reset` followed by a same-name repair.
- §15.1's last paragraph: no cell enters a compile-failing *definition* at the
  prompt and reads the file back; its band cites the failed-structural-form
  negative (`persist_failed_import_not_written_to_backing_neg`), the
  expression-only control and cell B, with that limit stated in the tag. One
  cell in the next `test` persistence visit closes it; not dispatched here.
- Leads from `dev`, unverified and not attributed as defects: (1) `/reset`
  still clears §14.4 watcher-driven error-set members that hold no failed
  source, while §14.4 item 4 and §14.6 name a successful recompile as the
  exit — the `release-path-bypass` sibling face, on a carrier no cell reads;
  (2) `/reset` still runs `watcher.clear_all()`, so after `/reset` an external
  edit that would repair a watched file may go undetected and the §14.6 exit
  works only at the prompt — and the authorities disagree
  (`design/int/repl-lifecycle.md` says the watcher continues across reset;
  `src/watch.rs` justifies `clear_all` by an arch item), so this one is a
  design inconsistency before it is a product defect; (3) a command that
  replies "not yet available"
  mutates state. Each needs a discriminating public observation before
  attribution; none is a condition of this correction, and none authorizes a
  full `/reset` feature. They route to `qa` intake with `design`/`spec` as
  the eventual owners.
- Annotation bands restored by QA (2026-09-22): §15.1 heading (prior cover
  re-judged valid for the unchanged clauses), §15.1 last paragraph, §15.2.3
  heading and retention paragraph, §18.8 exception clause — all `[Tested+Neg …]`
  citing cells A/B/C as applicable; no paired `[S122 — … RED …]` tag is
  needed because cell C is GREEN.

## CLI and IO exit-code evidence — executed (2026-09-22)

Provenance. Baseline `a7ec1f7d`; the working tree adds test-only lines to
`src/main.rs` (`#[cfg_attr(test, derive(Debug, PartialEq))]` on `ParsedFlags`,
a `flags_of` helper and three units) and cells in `tests/spec_10_io.rs` and
`tests/link.rs`. The diff was read line by line: no production parser, runtime
or harness line changed. Authorities: [CLI](../../repl/spec/00-cli-invocation.md)
§0.2, §0.2.1.1, §0.3, §0.5, §0.5.3; [IO](../../spec/10-io.md) §10.6.1;
[runtime](../../spec/12-runtime.md) §12.6. The independent review of this
delta (`.local/s122-cli-review-result.md`) passed it with no blocking finding. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
Its advisories: the stale link-cell name is already current below; the `--run`
half of `main_returning_io_bool_exits_zero_run_and_linked` duplicates
`spec_12_runtime::main_returning_non_int_produces_zero_exit_code` — accepted
redundancy, the allocation asked for the paired mode observation in one cell;
the `link_then_run` harness residual is allocated in its own section below.

Executed runs (logs under `.local/`). Binary units: <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`cargo nextest run -p cranelisp --bin cranelisp` 14 run, 14 passed
(`s122-cli-unit-dev-nextest.log`). Detection proof: the same command with two
faults planted in `parse_arg_flags` — the `"-o" | "--output"` arm split so
`--output` no longer sets the override, and the positional captured only at
`argv[1]` — 11 passed and the three new units failed on their intended
assertions (`s122-cli-unit-dev-mutation.log`); both faults were reverted
before the green run. Public cells: focused filter over `spec_10_io` and
`link` 12 run, 12 passed (`s122-cli-public-test-nextest.log`); both binaries
92 run, 92 passed (`s122-cli-public-test-binaries.log`). No full-suite run;
it belongs to the integration gate. Every public cell was GREEN on first
execution against the unchanged product: they are acceptance cells with no
RED leg, and none is claimed.

| Condition | Cell | Result | Class and detection |
|---|---|---|---|
| Non-`Int` inner result exits 0 with empty stdout, `--run` and linked (§10.6.1, §0.2, §12.6) | `tests/spec_10_io.rs::main_returning_io_string_exits_zero_run_and_linked`, `…::main_returning_io_bool_exits_zero_run_and_linked` | GREEN first run | Acceptance. `(Pure "s")` discriminates by construction an exit status narrowed from the result word (the string pointer's low bits); asserts `(Some(0), "")` for `--run` and for the linked executable spawned directly. Detection argued from the assertion, not observed. |
| `Pure 0` main with prelude-supplied `Pure` links and exits 0 (§10.6.1) | `tests/link.rs::link_main_returning_io_pure_zero_with_prelude_exits_zero` (renamed from `…_exits_zero_or_errors_clearly`) | GREEN | Acceptance. The either/or arm is retired; strict `assert_exit(0)`. |
| `--output <path>` writes the artifact there, default `<stem>` absent, the executable runs (§0.2.1.1) | `tests/link.rs::link_output_long_form_writes_named_path_not_default` | GREEN first run | Acceptance +Neg. Exit 23 from `main` proves the file at `out/custom` is the compiled program; `hello` absent is the negative. The short form is discharged by the single parser arm: unit `src/main.rs::tests::output_long_form_equals_short_form_in_any_position`, RED observed under the split-arm fault. |
| Output path without `--link` rejected: exit 1, `error` and `usage:` on stderr, no artifact (§0.2.1.1, §0.3) | `tests/link.rs::run_with_output_path_is_rejected_with_usage_and_no_artifact` | GREEN first run | Acceptance +Neg. Exit 1 rather than `main`'s 23 shows the program did not run; neither `x` nor `hello` is written. `--run` only; the gate is the single `!action_link` predicate in `parse_args`. |
| Target before or after the mode flag is equivalent (§0.5.3) | unit `src/main.rs::tests::target_before_or_after_mode_flag_parses_identically`; process twin `tests/spec_10_io.rs::run_mode_main_returns_pure_exit_code` (`--run user.cl`, exit 42) | 14/14; GREEN | Unit RED observed under the `argv[1]`-only fault. The twin observes the options-first order only: every harness spawn is `<mode> <target> <flags…>` (`tests/helpers/e2e.rs::materialise`), so no committed process cell exercises `<target> --run`. |
| Target between options; an option value stays adjacent (§0.5) | unit `src/main.rs::tests::target_between_options_keeps_option_values_adjacent` | 14/14 | Unit RED observed under the `argv[1]`-only fault (`--priority-workers 3 t --run` ≡ `--run t --priority-workers 3`). Unit-only. |

Limits, explicit:

- REPL-mode rejection of an output path is not observed; the link-only cell
  runs `--run`. Accepted on the single-predicate argument; a REPL cell joins
  the next `test` CLI visit only if the gate gains a second predicate.
- Target-first and between-option orders have parser-unit evidence only. The
  residual — a stage after `parse_arg_flags` that depends on argument order —
  has no carrier: `parse_args` consumes the order-free `ParsedFlags`.
  Reasoning-graded, stated in the §0.5 and §0.5.3 tags.
- §0.3: the link-only cell is the only committed cell asserting `usage:` for
  a CLI argument error; unknown flags, `--run` with `--link`, and the hint's
  positional-target content have no committed evidence. The §0.3 tag states
  this.
- §0.2's missing-`main`, missing-source-file and warnings-to-stderr clauses
  have no committed cell: `spec_05_definitions::multi_arity_call_from_main_batch_no_main_neg`
  asserts the *absence* of the no-`main` error when `main` is defined, not the
  missing-`main` path. Pre-existing gap, not opened by this delta; the §0.2
  tag names it.
- Observation, not a defect: the `USAGE` string and the link-only error name
  only `-o <path>`. No requirement pins the alias in the hint, and
  `user/cli-reference.md` documents both spellings. No filing.
- Pre-existing and outside this delta: the `// spec:` at `tests/spec_10_io.rs`
  for the IO-reuse cells cites a plan anchor that is not a `spec/10-io.md`
  heading (`spec_link_check` MIS-CITED). `test` owns the retarget.

Annotation bands restored by QA (2026-09-22): §10.6.1 and §0.2
`[Tested+Neg …]` naming the `String` and `Bool` linked cells, the `Int` exit
cells and the rejection cell (§0.2 retains the former run-mode parity cite and
names its uncovered clauses); §12.6 extended with the `String` cell; §0.2.1.1
alias and link-only paragraphs `[Tested+Neg …]`; §0.5.3 and §0.3 `[Tested …]`
with limits; §0.5's ordering sentence cites its unit. After restoration
`spec_coverage_reconcile --mode check` reports no cleared CLI/IO row and 0 dead
citations. References outside the QA surface were scanned for the renamed link
cell and the restored tags: none require a change.

## `link_then_run` harness observation — maintenance-check allocation (2026-09-22)

Source of the observation: `.local/s122-cli-review-result.md` advisory 3. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
Read against `tests/helpers/e2e.rs::materialise` and
`tests/helpers/e2e.rs::spawn_and_capture`, the 104 `link_then_run` call sites
across 43 test files, [CLI](../../repl/spec/00-cli-invocation.md) §0.2.1.1 and
`src/session_v4/lifecycle.rs::derive_link_output_path`. No build or run.

Finding. `spawn_and_capture` executes the produced executable only when the
compiler exited 0 **and** the path the harness derived exists; otherwise it
returns the compiler's own `CrOutput` (exit 0, `; Linking: …` on stderr,
`linked_execution_elapsed == None`) without error. The harness derives the
path as `<tempdir>/<file stem>`; §0.2.1.1 and the compiler place the artifact
**beside the source**. The two coincide only because every current caller
passes a root-level file. This is not a compiler defect: artifact placement is
GREEN under `tests/link.rs::link_default_output_is_entry_stem_no_extension`
(a nested source and its executable in the same directory) and
`…::link_output_long_form_writes_named_path_not_default`. It is a gap in the
instrument's honesty: a `link_then_run` cell that asserts exit 0 cannot tell
"the program ran and returned 0" from "nothing ran". Nine committed cells sit
in that position (`concurrency_spark::dependent_spark_dependency_panic_ferried_caught_link`,
`link::link_main_returning_zero_exits_zero`,
`link::link_main_returning_io_pure_zero_with_prelude_exits_zero`,
`link::link_repeated_platform_adt_marshal_does_not_corrupt_heap`,
`spec_08_name_shadowing` and `spec_03_types` link twins,
`stdlib_trait_impls::stdlib_link_mode_against_intrinsics_archive`,
`spec_12_runtime::catch_runtime_error_err_arm_link`,
`spec_12_runtime::apply_arg_panic_ferried_caught_link`); the 42 cells asserting
a non-zero exit, the stdout-comparing mode-equivalence permutations and the
safety-matrix link face with a non-zero expectation discriminate already.
Class: **maintenance check** — governs the `link_then_run` instrument, not
product acceptance; a failure blocks claims resting on that instrument only.

Conditions (harness; owner `test`, `tests/helpers/e2e.rs` and cells):

| Condition | Plausible wrong outcome | Cell (existing APIs, synthetic files, no planted fault) | RED reason today |
|---|---|---|---|
| H1 — `link_then_run` derives the artifact where §0.2.1.1 places it (stem beside the source), so a target in a subdirectory runs | Compiler writes `sub/hello`; harness looks for `hello`; compiler status returned | `.file("sub/hello.cl", "(import [primitives [Pure]])\n(defn main [] (Pure 23))").link_then_run("sub/hello.cl").output()`; assert `tmp_exists("sub/hello")` (compiler control), exit `23`, `linked_execution_elapsed.is_some()` | exit `Some(0)`, `linked_execution_elapsed == None`, while `sub/hello` exists — the miss is the harness's, not the compiler's |
| H2 — compiler exit 0 with the derived artifact absent is a `CrError`, never a `CrOutput` | Vacuous green on every exit-0 link cell | `.file("hello.cl", same program).link_then_run("hello.cl").cli_flag("--output").cli_flag("out/custom").try_output()` must be `Err` | returns `Ok` with exit 0 and no execution |
| H2 control — compiler failure through `link_then_run` still yields the compiler's `CrOutput` | Compile-failure assertions turned into harness errors | existing `link::link_module_referencing_discover_tests_extern_fails_with_friendly_message` stays GREEN unchanged | — |

Discrimination: exit 23 versus the compiler's 0 is the same construction as
the `--output` cell; the `tmp_exists` control attributes the miss to the harness
seam, and `linked_execution_elapsed` observes the mechanism directly rather
than inferring it from the status.

Acceptance evidence, minimal: H1 and H2 observed RED for the stated reasons
before the harness change and GREEN after, in one log; the H2 control and the
focused `--test link` binary GREEN; one further `link_then_run` binary from the
nine-cell list GREEN. Root-level callers are unaffected by construction
(`Path::new("user.cl").parent()` is empty), and a derivation mistake fails
every caller loudly, so the integration gate's full run is the backstop, not a
prerequisite. The correction is a `test` dispatch inside this increment; no
action, no `dev` or `spec` work, no compiler defect intake.

### Closure (2026-09-24)

Delivered by `test` at checkpoint `2fee9bb2` plus working tree, no commit
(`.local/s122-harness-artifact-test-result.md`): `tests/helpers/e2e.rs` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
derives the artifact as `tmpdir.join(file).with_file_name(stem + EXE_SUFFIX)`,
returns the new `CrError::LinkedExecutableMissing(PathBuf)` on compiler
success with that path absent, and still returns the compiler's `CrOutput` on
compiler failure; `tests/link.rs` §2 carries H1
(`link_then_run_executes_artifact_beside_nested_source`) and H2
(`link_then_run_without_expected_artifact_is_a_harness_error`), both
`// spec:`-anchored to `helpers-api.md` and to the
[CLI artifact-placement rule](../../repl/spec/00-cli-invocation.md). H2 adds `out/.keep` so
the compiler's `--output out/custom` succeeds, the same shape as the existing
`--output` cell, and recognises the error by its `Display` text. QA read the
diff and the three logs; no build or run by QA.

| Leg | Command | Observed | Reads as |
|---|---|---|---|
| RED, cells present, helper unchanged | `cargo nextest run --no-fail-fast --test link -E 'test(…nested_source) \| test(…harness_error)'` — `.local/s122-harness-artifact-before.log` | 2 run, 0 passed, 2 failed. H1: `tmp_exists("sub/hello")` passed, then `tests/link.rs:172` `left: Some(0) right: Some(23)`, stderr only `; Linking: cc -o hello …`. H2: `got Ok: exit Some(0), linked_execution_elapsed None` | Both RED for the stated reasons: the compiler wrote the artifact, the harness looked at `<tmpdir>/hello` and handed back the compiler's status; nothing ran | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| GREEN, helper changed, cells unedited | `cargo nextest run --no-fail-fast --test link` — `.local/s122-harness-artifact-after.log` | 25 run, 25 passed: H1, H2, the H2 control `link_module_referencing_discover_tests_extern_fails_with_friendly_message`, and the nine-cell members `link_main_returning_zero_exits_zero`, `…_io_pure_zero_with_prelude_exits_zero`, `…_repeated_platform_adt_marshal_does_not_corrupt_heap` | Detection proven at the harness seam; compile-failure `CrOutput` preserved; root-level callers in this binary unchanged | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Further nine-cell binary | `cargo nextest run --no-fail-fast --test spec_12_runtime` — `.local/s122-harness-artifact-spec12.log` | 98 run, 98 passed, including `catch_runtime_error_err_arm_link` and `apply_arg_panic_ferried_caught_link` | Those two exit-0 cells now certify an executed program | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

Adequacy: sufficient for this maintenance check. The pre-fix RED is observed,
not inferred; the H2 control discriminates fail-closed from fail-everywhere;
the detection cells were not edited between legs. Five of the nine exit-0
cells have executed GREEN under the fail-closed harness. `helpers-api.md`
§Errors, the `link_then_run` doc line, the `linked_execution_elapsed` field
and the artifact-path paragraph now state the delivered contract; `helpers.md`
§Output already reads `Some` only when the executable was launched and needs
no change. No spec requirement changed, so no `Tested` band moves; no defect
intake, action or `dev`/`spec` work arises.

Limits, explicit:

- No full-suite run. The other 41 `link_then_run` binaries — including the
  remaining four exit-0 cells (`concurrency_spark`, `spec_08_name_shadowing`,
  `spec_03_types`, `stdlib_trait_impls`) — have not executed against the new
  helper. Root-level callers derive the identical path by construction
  (`EXE_SUFFIX` is empty on Linux), and `test`'s grep found no caller passing
  `-o`/`--output` through `link_then_run`; the integration gate's full run is
  the backstop. A RED there of the form `link succeeded but the expected linked
  executable … was not produced` is the instrument working, not a regression:
  it names a cell whose green was vacuous.
- The `EXE_SUFFIX` leg of the derivation is Linux-observed only; parity with
  `derive_link_output_path` on a suffixed platform is by reading, not by run.
- Stdout-only `link_then_run` cells were not individually classified; they
  already discriminated by construction and are unchanged.
- QA's advisory record (`.local/s122-harness-artifact-qa-result.md`) placed <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `; Linking:` on stdout; the log shows stderr. Corrected above; no assertion
  depended on it.

## Backend cleanup QA triage — cache-seam lifecycle discard and R4 sanitize (2026-09-24)

Source: the two inspection-only intake questions in the S115 backend design
consolidation (`.local/s122-s115-backend-design-result.md`). Read-only source <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
triage; no build, run or test edit. A scratch-directory probe with the built
binary was attempted and refused by the sandbox, so neither lead carries an
executed observation here — every claim below is source-derived and says so.

### C-A — cache lifecycle-validation hardening (deferred by user)

User ruling, 2026-09-24: the compiler is the cache writer; handling deliberate
or negligent cache corruption does not currently justify added complexity.
The proposed `LifecycleInvalid` API change and tampered-cache test allocation
are withdrawn from active S122 work. Existing checks remain unchanged.

Known limitation retained: the backend decoder propagates only
`LifecycleError::InstanceKeyMismatch` from `validate_lifecycle`; other refusals
are discarded and the integration restore path adds no later validation.
No failing reproduction or downstream wrong-code outcome has been executed.
The earlier risk argument concerned invalid cached tables, not evidence that
the compiler produces them during normal operation. C-A is accepted residual
risk for now, not a delivery gate or a request awaiting approval.

The existing design record is `design/int/int.md` §7.5. Revisit
prioritization if evidence implicates compiler-written caches or the user
chooses to expand corruption handling; do not reopen solely because a
hand-edited cache can violate an invariant.

### C-B — sanitized inner names across instances of one template (asserted → constructible falsifier, repro allocated)

Source facts, verified 2026-09-24:

- A mono instance's symbol is its storage key,
  `crates/cranelisp-types/src/lifecycle.rs::concrete_callable_key`, rendered
  `(owner [params] result)` with qualified type names — for example
  `(user/f [user/A-B] primitives/Int)`.
- `crates/cranelisp-backend/src/compiler/resolution.rs::inner_fn_discriminator_for`
  maps every non-`[A-Za-z0-9_]` char of that name to `_`. The reader admits
  `_`, `-`, `?` and `!` as symbol constituents
  (`crates/cranelisp-frontend/src/reader.rs::is_symbol_char`), so type names
  `A-B` and `A_B` (or `A?B`) produce byte-identical discriminators.
- The lambda body name is `__lambda_{discriminator}{start}_{end}__`
  (`crates/cranelisp-backend/src/compiler/control_flow/lambda.rs::compile_lambda`);
  instances of one template share the span; `define_function` is not
  idempotent. The body is defined before the capture glue is built
  (`compile_lambda_body` precedes `build_closure_drop_glue`), so in one batch
  the collision surfaces as a loud `Duplicate definition of identifier`
  codegen error, and the silent `emit_capture_dec_glue` reuse is unreachable
  there.
- The only unit witness,
  `crates/cranelisp-backend/src/compiler/resolution/tests.rs::inner_fn_discriminator_uniquifies_per_mono_instance`,
  compares names that differ in alphanumerics; nothing exercises two names
  differing only in collapsed characters.

Classification: a source-derived prediction of a `wrong-reject` on a
spec-valid program (two product types whose names differ only in `-`/`_`,
one generic function containing a `fn`, instantiated at both), not an
observed defect. Reachability is not disputed by anything in source; it is
unobserved. The mechanism is the 0640 class (`A-B`/`A_B` collapsing to one
symbol) at a sibling seam, which makes it material: the fix is a
backend-internal injective escape with no public surface.

| Condition / class | Required observable | Lowest discriminating evidence | Control | Limit |
|---|---|---|---|---|
| C-B unit, A (mechanism) | `inner_fn_discriminator_for` yields distinct strings for two instance names differing only in collapsed characters | `dev`(backend) cell beside the existing discriminator test: `(user/f [user/A-B] primitives/Int)` versus `(user/f [user/A_B] primitives/Int)` must differ | The existing alphanumeric-difference cell | RED today by construction; it names the seam, not the symptom |
| C-B e2e, A (acceptance) | A program defining `(deftype A-B [x :Int])`, `(deftype A_B [x :Int])`, a generic `(defn f [v] (let [g (fn [] v)] (g)))` and a `main` applying `f` to one value of each type runs and returns the expected value in REPL, `--run` and `--link` | `test` authors the minimal repro through `run_through_all_modes`, `PreludeVariant::None`, tracing to `spec/01-lexical.md` §1.4.1 and `spec/04-expressions.md` §4.5.1; the capture makes the glue name collide as well as the body name | The same program with `A-C` in place of `A_B` (names distinct after sanitizing) must pass | Predicted RED in every mode with the duplicate-definition message; if GREEN, the prediction is refuted and the pair becomes R4's cross-instance witness, which the register lacks either way. If REPL accepts across two turns while `--run` refuses, record `mode-divergence` as a second face |

`// defect:` on the e2e cell, if RED: `class=wrong-reject
locus=crates/cranelisp-backend/src/compiler/resolution.rs::inner_fn_discriminator_for
found=S122 owner=/dev`. The R4 register row is `arch`'s to regrade after the
observation; `design`(backend) already carries the asserted claim with this
falsifier in `design/backend/s115-carrier-and-rc-sweep.md` §4.

### C-B closure — prediction reconciled to executed evidence (2026-09-24)

QA inspected the recorded runs; no QA rerun, build or source edit.

Executed evidence at `6c1fe761` plus the S122 working tree:

- **e2e RED before correction.** `tests/inner_fn_sanitized_name_collision.rs::generic_capturing_lambda_at_hyphen_and_underscore_type_names_runs_in_all_modes`
  fails in all six permutations (run `a7297f9b`, `.local/s122-cb-test-run-final.log`; <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  untruncated output `.local/s122-cb-diag.log`). `--run`/`--link`, fresh and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  cached, exit 1 with `Duplicate definition of identifier:
  __lambda__user_f__user_A_B__user_A_B___114_123__`. REPL, fresh and cached,
  exits 0: the `main` turn is rejected with the same identifier at span
  `20..29`, then `(main)` reports `undefined variable: main`; no value is
  observed. Control `…names_distinct_after_sanitizing…` (`A-C`) is GREEN, 7 in
  all six.
- **Unit RED before correction.** `compiler::resolution::tests::inner_fn_discriminator_separates_names_differing_only_in_escaped_chars`
  fails on the QA pair with both sides `_user_f__user_A_B__primitives_Int___`
  (run `3edaea23`, `.local/s122-cb-dev-red.log`); the existing alphanumeric <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  cell and four sibling naming cells pass in the same run.
- **GREEN after correction.** Focused resolution units 6/6 (run `5f687fb4`);
  both e2e cells across six permutations 2/2 (run `bbc8b20b`);
  `-p cranelisp-backend` 594/594; `regression` + `ownership_fences` +
  `drop_glue_legacy_emitter_fence` 133/133.

Reconciliation:

- The prediction holds in symptom, mode set and message. Class `wrong-reject`
  and locus `inner_fn_discriminator_for` are confirmed, not inferred: the unit
  RED observes the collapse at that seam, and the e2e control differs from the
  repro only in the collapsed character.
- Not `mode-divergence`: every mode rejects. The REPL face is a rejected turn
  at exit 0, so the e2e cell discriminates by observed value, not exit code.
- Two immaterial deviations from the allocated row: the failing key is
  `(user/f [user/A_B] user/A_B)` (result type is the ADT, not `Int` as the
  example spelled), and the repro uses `[:primitives/Int p]` because the row's
  `[x :Int]` field syntax was invalid. Neither touches the mechanism; the unit
  pair keeps `primitives/Int` and differs only in the parameter segment.
- Detection is established at both layers by the recorded RED-for-the-intended-
  reason → GREEN sequence; no planted fault or mutation run is owed.

Adequacy: the C-B unit and e2e conditions are discharged. The cross-instance
property of span-derived inner names now has acceptance evidence at both
layers, and the e2e guard is a GREEN regression guard. Public API unchanged.

Limits:

- Not a full-suite claim. Exposure of the unrun remainder to the new spelling
  is bounded by inspection only: no test or fixture matches an inner-fn name by
  exact spelling (`tests/regression.rs` mentions are comments), and the names
  are not persisted in `SymbolTable`. `BUILD_ID` cache invalidation is dev's
  source claim; the cached permutations ran in fresh tempdirs and observe no
  stale cross-build cache.
- The unit composes through `closure_drop_glue_name` only; lambda-body
  composition is covered by the e2e. Adequate, since the property lives in the
  prefix.
- The `__curry_{target}_…` `target` component was not re-examined for
  injectivity (dev's report). It is an existing R4-census codepoint, recorded
  as a residual for `arch`'s regrade, not a new allocation.
- Independent review had not reported when this record was written; a review
  finding routes through `sprint` and may reopen this closure.

Handoffs, none of them QA edits here: `arch` regrades R4's inner-name families
against these witnesses and carries the curry-target residual; `design`(backend)
supersedes the `s115-carrier-and-rc-sweep.md` §4 asserted note (falsifier
observed; map now injective); `test` on commit moves the guard's `// Open:`
framing to past tense and adds `fixed=S122/<sha>`. QA's own pending band edit,
outside this invocation's writable set: add the repro as one more `[Tested …]`
citation on `spec/04-expressions.md` §4.5.1 only — no `+Neg` promotion, and the
lexical chapter's simple-symbol row is not promoted from one cell. C-A is
deferred by the user; its current disposition is recorded above.

### 0637 tracking closure (QA surfaces)

`memory-safety-coverage.md` §4 table row and §7 cross-reference now state the
sibling-slot arm as landed and the filing as resolved, and route the open
cache-seam residual to C-A. The S115 instrumentation matrix carried a dated
closure addendum; the matrix is now retired to Git (revision `a07823d8`). No
other QA-owned surface names 0637.

## S68 obsolete-instrument retirement (2026-09-24)

ACT-0984 is resolved. The obsolete link-mode trace rejection cell and its
header references were deleted (77 lines); its filing and Decision 0040's
superseded citation record are retired. The verbatim fixture probe exited 1
with only the non-IO-main diagnostic: `primitives/Trace` was the return type.
The cell's lowercase "trace" match came solely from its filename. There was
no linker or trace-runtime failure. Existing positive linked-trace tests and
the wrong-main-type negative cover the current requirements; no replacement
or spec coverage promotion is needed.

The same binary exposed a second obsolete instrument: a primitive-entry
source grep that had matched only a comment since S117 (`d1c34699`), then
failed when `7134cb28` removed the comment. Its 60 lines were deleted without
replacement: the live-table unit
`crates/cranelisp-primitives/src/tests.rs::every_entry_is_def_kind_primitive`
already checks origin and lifecycle shape, which is the governing rule
(`design/primitives/primitives.md` invariant 6). Its negative leg — no
`Code::Primitive` in primitives code — is structurally discharged: primitives'
manifest names no backend crate, and
`s68_code_enum_has_no_primitive_marker_variant` fences the variant at its
owner. This was an instrument failure, not a compiler regression.

Final evidence: `cargo nextest run --no-fail-fast --test s68_primitives_uniform`
passes 8/8. The earlier `cargo check --tests` passed with only the known nix
future-incompatibility warning; no imports changed afterward. No full-suite
claim. Logs: `.local/s122-act0984-probe.log`, `.local/s122-act0984-check.log`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
and `.local/s122-s68-source-test-run.log`; source checkpoint `f84a6d69` plus <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
the deletions. QA's allocated conditions are satisfied.

Retained observations: the remaining source-grep assertions are comment-blind;
the non-IO-main diagnostic uses an empty span (`codegen error at 0..0`). These
are recorded limitations/intake, not newly allocated gates. C-A remains
user-deferred.

## Cache documentation leads — QA intake (2026-09-24)

Source: the three cache observations the Binary/int design result carried into
[`int.md` §16.0](../../design/int/int.md#160-open-binaryint-obligations-verified-against-source-2026-09-21).
Read-only intake at `bad445da` plus the documentation working tree. No build,
run or test edit: every claim below comes from reading source and records no
executed observation.

The user's C-A ruling covers deliberate or negligent corruption of
compiler-written caches. It does not cover a cache that goes stale because an
input the compiler does not control changed. Examples are an edited dependency
source and a platform DLL that is missing or refused. The cache design treats
those as ordinary invalidation:
[module caching §1 goals 1–2, §3, §6 and §10](../../design/backend/module-caching.md#3-cache-key-design).
It requires that stale caches are never served and that a cached module
matches a fresh compile.

| ID / class | Required observable and plausible wrong outcome | Lowest discriminating evidence and allocation | Existing evidence / limit |
|---|---|---|---|
| CD-1 A — dependency-hash validity (priority: required) | A program with a cached importer behaves exactly as it does under `--no-cache` after one of that importer's dependencies changes. Two wrong outcomes are plausible. (a) Signature leg: the importer `a` restores against its stale typecheck, so a program that is ill-typed under fresh compilation runs, or runs through a mismatched ABI. (b) Layout leg: the dependency `b` changes compatibly by inserting a concrete `defn` before the called one, and cached `a` calls through a slot index that now names a different function. | `test` writes one minimal repro in `tests/cache.rs` with the shape `main → a → b`, run twice in one project, so that `a` itself is cached and unchanged. The signature leg changes `b`'s exported parameter type. With `--no-cache` this is a type error at `a`'s call site; the cached run must match it. The layout leg inserts a new concrete `defn` ahead of the called one; the value must match `--no-cache`. For each leg, the control is the same second run under `--no-cache`, which differs only in cache use. Cover `--run` and `--link`: link reuses cached objects. Tag it `// defect:` only after a RED is observed, with the class chosen by the observed face. `dev`(src) owns the attributed unit at the writer/restore seam when a fix is scheduled. | Source: `cache_restore.rs::cache_validity_check` passes an empty dependency map, and `nice_worker.rs` records `HashMap::new()` ("future enhancement"). Backend `check_manifest` therefore never runs its dependency loop. Every existing dependency-change cell makes the fresh CLI target the importer, which is never cache-restored (`cache_multi_module_invalidation_dependency_change`, `cache_invalidation_on_dep_change_e2e`, `cache_invalidation_transitive_pipeline`, `cache_prelude_change_invalidates_user_module`), so none can discriminate this case. That is the coverage attribution. Both legs were observed RED and are GREEN under the correction; see [delivered adequacy](#delivered-adequacy-2026-09-24). |
| CD-2 A — platform-miss fall-through (priority: advisory) | When a cached module's recorded platform DLL is absent or refused at restore, the run ends with the same platform-load diagnostic as `--no-cache`. It must not crash, report a conflicting-state error, or complete against the decoded table. A second importer of that module must not accept the abandoned table as satisfied. | This is a bounded later handoff to `test`, sequenced after CD-1. Extend the existing two-run platform cache round-trip in `tests/spec_platforms_adt.rs`. Leg 1 makes the DLL unavailable on the second run, with a single importer. Leg 2 is the same with two importers. The control for each leg is the same second run under `--no-cache`, whose diagnostic is the expected oracle, plus the existing DLL-present cache hit. Any fix belongs to the `dev`(src) restore path. | Source: `try_cache_hit_load` calls `install_cached_table` before `reresolve_cached_platforms` and returns `Ok(false)` with the table installed. Its `contains_key` guard returns `Ok(true)` for any later importer. No test takes this branch. If the DLL is absent, the fresh path also fails, which bounds the impact to crash or misattribution. A DLL that is refused and then accepted on the fresh path could let a second importer compile against the stale table; this is unobserved. |

**CD-3 — cached-object load diagnostic: observation only, no allocation.** The
misattributed "orchestrator-sequencing bug — clause not in memory" message
needs a cached object that fails to load after its metadata validated. A
missing `.o` is already a miss, so this means a malformed or incomplete
compiler-written object, which falls under C-A. The failure is not lost:
`worker.rs::handle_cached_codegen` marks the module failed. Revisit if CD-1,
CD-2 or another observation shows such a load failure in normal operation.

Open handoffs from this intake are listed under
[outstanding risk and next allocation](#outstanding-risk-and-next-allocation).

### CD-1 reconciliation — observed defect (2026-09-24)

QA read the committed cells and the recorded runs (`5b1a843b`,
`.local/s122-cd1-cache-repro-result.md`); no QA build, run or test edit. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

Observed, in two consecutive targeted runs: the four cells in the
`tests/cache.rs` section "Dependency change under an unchanged,
cache-restored intermediate importer" are RED — signature and layout legs,
each under `--run` and `--link`. The signature leg runs an ill-typed program (exit 107 where
the uncached oracle rejects with a `String` mismatch). The layout leg calls
`e` instead of `f` (99 where the oracle gives 11).

Evidence adequacy — adequate as the defect record and as the fix's e2e
acceptance evidence for direct imports:

- The arming step (nothing changed, trace shows `cache hit (.meta valid) for
  a`) proves the subject restores `a`; the cell cannot pass through the fresh
  path. It stays valid after a fix, and it discharges the intake's "unchanged
  dependencies keep the importer cached" leg in the three-level shape.
- The `--run` control differs from the subject only in cache use, and
  `a.o` is byte-identical afterwards. The `--link` control is a fresh project
  because `--link` refuses `--no-cache`; each control is also pinned to an
  independent oracle, so equivalence does not rest on the control alone.
- The gate asserts behavioural equivalence, not a cache miss. That is correct:
  the design may permit a hit that re-resolves against the new `b`.
- Recorded RED for the intended reason satisfies the pre-fix detection proof;
  the fix owes GREEN on the same cells with the arming step still GREEN.

Attribution:

- **Symptom and cache-use dependence: confirmed** by the controls above.
- **Locus `src/process_form/cache_restore.rs::cache_validity_check`:
  confirmed by source, mechanism provisional.** Backend `check_manifest`
  iterates only the caller-supplied current map, so the restore seam's empty
  map makes the comparison vacuous whatever the writer recorded. The
  writer's empty record (`session_v4/nice_worker.rs`) alone would cause
  misses, not stale service; it is a co-requisite for keeping importers
  cached, not the stale-serve mechanism. The existing backend unit
  `check_manifest_transitive_dependency_change_invalidates` shows the
  comparison discriminates when given a map (not re-run here).
- **Refuter:** with the restore seam supplying the importer's current
  dependency hashes and the writer recording them, any of the four cells
  stays RED, or the arming step turns RED.
- **Class: one mechanism, one class across all four cells.** The face tokens
  (`wrong-accept`, `enumeration-miss`) are superseded. The key under which the
  cached module is validated omits a determinant of its content, the class
  `drop-glue-underkey` anticipated generalizing when a non-glue sibling
  appeared. The class becomes `artifact-underkey`; the vocabulary in `tests/AGENTS.md` and the affected test tags now use
  that class under QA's vocabulary authority.

#### Correction evidence — transitive dependency record ([`int.md` §7.6](../../design/int/int.md#76-dependency-record-and-validity))

The correction is int-private: each manifest entry records the source hash of
every module in its transitive closure, and validity is driven by the recorded
keys. That shift changes which failure is silent. As built, the vacuous
comparison served stale. After the correction, an **under-recorded** map (a
missed edge kind, an empty or partial stand-in, a restored member contributing
only itself) serves stale silently. An over-recorded or unsettled member only
causes a miss, which the arming steps and existing hit cells observe. The
delta therefore weights evidence toward under-recording.

| Condition | Plausible wrong outcome | Lowest discriminating evidence | Owner |
|---|---|---|---|
| CL-A — direct dependency (unchanged condition) | Cached importer served against a changed direct dependency | The four `cache_dep_*` cells, recorded RED, turn GREEN with their arming steps GREEN | `dev` turns GREEN; no new `test` work |
| CL-B — change reaching an importer only through an unchanged intermediate (added) | A direct-imports record: `c` records only `{a}`, `a` is unchanged, so `c` restores stale | New `--run` cell, shape `main → c → a → b`. `a` only re-exports `(export [b [f]])`; `c` imports `[a [f]]` and calls `(f 5)`. Signature leg as in CD-1. Arming: with nothing changed, both `a` and `c` restore from cache. Oracle and control: `--run --no-cache` on the edited sources | `test`, RED before the fix |
| CL-C — importer rebuilt over a restored intermediate (added) | Session cache state does not keep a restored member's validated record, or the builder treats a missing record as empty, so rebuilt `c` records `{a}` alone | Same fixture as CL-B. After the cold run, edit only `c`, adding a comment line so its source hash changes. Arming: `a` restores and `c` rebuilds. Then edit `b` and compare with `--run --no-cache` | `test`, RED before the fix |
| CL-D — record builder (added) | An edge kind is omitted, an unsettled member is recorded as empty or partial, or a synthetic module is keyed | Module units: see `dev` completion below | `dev` |
| CL-E — validity query (changed) | A recorded member's current hash is not compared, or an unresolvable member hits | Seam unit at `cache_restore.rs::cache_validity_check`: see `dev` completion below | `dev`, RED before the fix |
| CL-F — no over-invalidation (retained fence) | Unsettled-at-write timing or a wrong prelude lookup leaves modules missing on every run | Existing hit-asserting cells in `tests/cache.rs`; the three `tests/search.rs` pins, including `search_index_to_import_is_meta_cache_hit`; the prelude and submodule cache cells; the CL-B and CL-C arming steps | Existing; `dev` keeps GREEN |

Why these layers:

- **CL-B discriminates the closure from a direct-imports record** only through
  the shape's construction: under direct imports, `c`'s record holds `a` alone,
  and `a`'s source never changes. Its RED as built proves only that it detects
  stale service. No legitimate build records direct imports only, so that RED
  is not observable. The seam observation is the CL-D chain row. Falsifier:
  with the correction in place, CL-B is GREEN while that chain row is absent
  or RED.
- **Why `a` re-exports only.** Its sole edge to `b` is then a re-export target,
  and its entry comes from the no-object writer. So CL-B also discriminates a
  missing re-export edge, and CL-C discriminates a no-object writer that
  bypasses the builder. Contingency: if a re-export-only `a` does not restore
  from cache as built, `test` reports this, gives `a` a concrete `defn` called
  by `c`, and the no-object writer then relies on the structural criterion
  below.
- **`--run` alone suffices for CL-B and CL-C.** The builder and the validity
  query are shared by all modes. The CD-1 `--link` cells already show that
  link restores through this seam.
- **CL-C covers what the builder units cannot.** Those units use a constructed
  session state. CL-C is the only observation that the real restore path
  stores the validated record that the builder reads.

#### Delivered adequacy (2026-09-24)

QA read the working-tree correction (`src/cache/dependency_record.rs`, its
unit module, the retry in `src/session_v4/lifecycle.rs::wait_object_complete`), the `dev` and
`review` results and the recorded logs. No QA build or run.

**Verdict: adequate for CL-A to CL-F; the correction may land.** It protects
dependencies reached through imports, re-exports, declared children and the
prelude. It does not close CD-1 as a class: while F1 below is unresolved, the
§7.6 opening sentence must not be recorded as satisfied.

| Condition | Executed evidence | Judgment |
|---|---|---|
| CL-A | The four `cache_dep_*` cells, recorded RED under `--run` and `--link`, are GREEN with their arming steps in the targeted and final full runs | Adequate |
| CL-B, CL-C | `test` observed both RED for the intended reason: arming, `c.o` identity and control legs passed, and the cached run exited 107 where the uncached run rejects with the `String` mismatch. Both are GREEN after the fix. The re-export-only `a` restored, so they also discriminate a missing re-export edge and a no-object writer that bypasses the builder | Adequate |
| CL-D | Builder units: fresh chain, restored member without a table walk, the six-row edge matrix, prelude absent when the bit is clear, compiler-owned and self exclusion, the three representable unsettled cases. Restored-without-record is unrepresentable because `LoadedSource::Restored` carries its record | Adequate; the chain row discharges CL-B's falsifier |
| CL-E | Five seam units: 4 RED with the unchanged case passing, then 5 GREEN. Limit: the RED ran the surviving `validate` signature with as-built empty-map semantics, not the removed `is_cache_valid`; the recorded e2e REDs cover the original | Adequate |
| CL-F | `tests/cache.rs` 52/52 and `tests/search.rs` 42/42, including `search_index_to_import_is_meta_cache_hit`. The fence fired: the first full run failed both `exemplar_ownership_residue_s116` warm cells because declared children importing `super` lost their entries (review F2). The correction defers an unsettled entry and retries it before the only manifest flush. `a_child_written_before_its_parent_settles_is_recorded_once_it_has` was RED under a no-op retry; it and both warm cells are now GREEN | Adequate; F2 is resolved |
| Structural | `review` confirmed one edge definition, one builder behind every writer, validity only through a current-hash source and no empty-map record. `manifest_globals_current` passes an empty map only as a global-key probe | Adequate |

The final full suite ran 6049 tests: 6048 passed, 1 failed, 1 skipped. The
failure is the maintenance check
`citation_drift::project_documents_conform_to_the_checked_in_declaration`. It
reports document-checker findings over the integrating documentation tree and
names no changed symbol. It blocks document claims, not CD-1 acceptance; root
disposes of it at integration.

#### Outstanding risk and next allocation

Neither required item is a user-accepted residual. Both come before any claim
that CD-1 is closed.

| ID / priority | Risk | State | Smallest next evidence |
|---|---|---|---|
| F1 — FQ-reference dependency (required) | A module whose only use of `b` is a qualified reference has no edge to `b`, which §8.5.4 admits without an import. An ordinary edit to `b` then restores it stale (`artifact-underkey`), or nothing loads `b` for the restored object (`enumeration-miss`). This is a source edit, not cache corruption, so C-A does not cover it | Qualified **callable** references: corrected by [callee-module edges](../../design/int/int.md#761-callee-module-edges) and adequate as a bounded correction ([F1 acceptance](#f1-acceptance-and-qr-classification-2026-09-25)). Every other qualified-reference kind: the measured QR REDs below | FN-1 fence, armed ([alias-only correction](#alias-only-import-registration-fixme-0798--correction-adequacy-2026-09-25)); QR disposition by `arch` and the user |
| DV3 — fresh module over a restored module (required intake) | A spec-valid program failed on a warm run. A freshly re-typechecked declared test child reported `'assert-true' not found in module 'testing.assertions'` while that module restored (first full run, both `exemplar_ownership_residue_s116` warm cells). Deferral removed this trigger, not the mechanism. Editing only such a child reaches the same shape | Observed once; mechanism unknown; no minimal repro | `test`, one stdlib-free `tests/cache.rs` cell. `grp.cl` declares `(mod asserts)`, and `grp/asserts.cl` defines `one`. `lib.cl` declares `(mod- test)`, and `lib/test.cl` imports `[grp.asserts [one]]` and calls it. `main` imports `lib`. Run cold, then warm with nothing changed (arming: `grp.asserts` and `lib.test` hit). Append a comment to `lib/test.cl` only and compare with `--run --no-cache`. If GREEN, add one variant whose child also imports `super` (the exemplar shape) and report. If RED, add the sibling that differs only in `asserts` being a top-level module, to control the declared-child cause |

Advisory and unallocated; each awaits its owner:

- **F3 — record conflicts and write-time reads.** A walked member's loaded
  hash overrides a restored member's recorded hash, and the builder reads the
  stash at write time. After an in-session change, both under-record. The
  unit `hashes_are_the_versions_this_session_loaded` pins the current rule,
  which §7.6 does not state. `design`(int) rules: make a conflict `Unsettled`,
  or record both paths under *Unprotected* with falsifiers. No repro is
  allocated, because a deterministic e2e face needs nice-worker ordering
  control.
- **F4 — a prelude that was absent.** The builder drops the prelude edge when
  no prelude loaded, so adding a `prelude.cl` later is undetected. The face is
  a wrong-accept of a bare name that the new prelude makes ambiguous. It needs
  a project that had no prelude. `design`(int) records or protects it.
- **Index-writer entries.** An index-written entry whose member this session
  never loaded stays unsettled and is dropped at session end. This is
  source-read and causes misses only. `design`(int) records it with `dev`'s
  observations on index edges and empty index `.meta` structural fields,
  which bear on ACT-0952.
- **F5 and F6.** `dev` removes the uncalled
  `introduce_module`/`try_load_cached_for_introduction` install path, which
  skips `validate`, and resolves the duplications at its next visit.
- **Reactor panic, `dev` observation 6.**
  `spec_10_io::resource_serial_diff_token_parallelizes` panicked once in the
  first full run with `reactor suspended with no armed interest`. It passed
  alone and in the final run. No cache is involved: each run uses a fresh
  tempdir. It joins the unattributed run-dependent members of
  0694;
  QA's filing edit is outside this dispatch's write scope.
- Unchanged: the `startup_latency` before/after run, if restore-time closure
  hashing is questioned, and the trait-home reverse-dependency question, which
  `design`(int) establishes from source before QA allocates.

Unprotected paths recorded by design in `int.md` §7.6, not allocated:

- a platform DLL signature change made without a `.cl` edit;
- a same-session disk edit to a loaded dependency before an importer restores;
- corrupt cache content.

Only the last has a user decision: the user deferred C-A hardening, and that
deferral still binds. The first two are design records, not user-accepted
residuals.

Limits:

- Every `process_form` restore caller reaches validity through
  `try_cache_hit_load`, so no per-caller or REPL cell is allocated.
- The signature leg's body ignores its argument, so the memory-safety
  consequence of the mismatched ABI was never probed.
- The `--link` signature cells compare compiler stdout from two failing links
  in different projects.

Retained observation, not CD-1: a dependency's diagnostic location. Under
`--link`, and under `--run` for the four-module shape, the uncached signature
diagnostic renders at `main.cl:1:1 … 0..0`. In the three-module `--run` cell,
`a.cl`'s span `69..74` renders as `main.cl:3:24`, which is byte 69 of the
entry file. This is a candidate wrong-file span and a candidate
`mode-divergence`. It stays unallocated until `spec` confirms whether a
dependency-failure location is normative.

Pending, in order:

1. `test` confirms the commit that carries the CD-1 correction (its F1 record
   names `94486f24`), then adds `fixed=S122/<sha>` and past-tense framing to
   the six CD-1 cells.
2. The F1 items under [F1 acceptance](#f1-acceptance-and-qr-classification-2026-09-25).
3. `arch` and the user dispose of the five measured QR kinds. QA records no
   acceptance on the user's behalf.

The `design`(backend) remaps B1–B5 are documents and comments only, and are
not evidence-bearing.

### Unverified evidence leads — candidates, not defects (2026-09-24)

Neither lead has an executed observation. Neither gates S122.

- **Panic-sentinel consumers** (`design/backend/backend.md` §7). Graded there
  as asserted with a named falsifier: a panic site's sentinel `0` reaching a
  heap dereference before the invocation returns. Plausible wrong outcome:
  a heap-typed callee panics and its caller dereferences the `0`, so the
  process faults instead of reporting and, in the REPL, surviving
  (`spec/12-runtime.md` §12.7.2). Proportionate next evidence, advisory and
  scheduled by `sprint` when convenient: `test` first checks whether
  `tests/spec_12_runtime.rs` already has a heap-consuming caller of a
  panicking callee; if not, one `PreludeVariant::None` probe in `--run` and
  the REPL. A RED becomes defect intake; a GREEN lets `design`(backend) cite
  it as a witness, not a proof for every consumer shape.
- **M3 ledger and DLL-side frees** (`.local/s122-platform-capture-doc-result.md` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  finding 3). An instrument-capability question, not a product defect.
  Source supports the concern: `design/intrinsics/diagnostic-modes.md` §3
  names intrinsics `alloc::dealloc` as the only free funnel, but platform
  `CLHeap::dec_rc` frees through the DLL's own `std::alloc::dealloc`,
  bypassing the host counters. If so, M3 would report correct capturing code
  as leaking and cannot serve as the capture-RC falsifier that
  `platform-dlls.md` §4 names as a candidate. No allocation now: nothing
  relies on M3 over a DLL-freeing workload. Before anyone upgrades that grade
  through M3, `test` runs one marginal pair differing only in extra calls to
  a capturing extern; a non-zero residual on correct code confirms the
  limit. `design`(intrinsics) owns the "only free funnel" wording.

### Deferred-record provenance — D1 triage (2026-09-24)

QA refutes the ABI-changing-parent/BROKEN-child trigger in the finding-scoped
review: the live-dependent guard rejects that turn before publication or
persistence. The recorded cross-module refusal tests pass. The specific
`super`-child edge is not separately executed.

A distinct macro-redefinition trigger remains plausible: a deferred child's
record is rebuilt at flush after an allowed macro edit advances a dependency's
stashed hash. QA holds acceptance of the deferral correction on one armed
REPL-to-restart cell and its non-deferred sibling control. The authoritative
requirement is [macro restart semantics](../../repl/spec/18-redefinition.md)
§18.4; the implementation contract is [dependency record validity](../../design/int/int.md)
§7.6. This is source-supported intake, not an observed defect.

Allocated to test: main declares kid; kid imports super/helper and mac/k, and
compiles helper plus k. Arm the child's deferred-write trace at startup, verify
the type-changing helper turn refuses, then switch to mac and change k's
expansion from1 to100. After quit, compare cached and no-cache batch runs:
expected107, suspected stale8. The matched control removes only the super
dependency (uses literal7), must not defer, and should give107 on both paths.
An unarmed run is not GREEN evidence. Tag a defect only after RED. If the
control also serves stale, reattribute rather than blaming deferral.

Execution update (2026-09-25): D1 is UNARMED, neither confirmed nor refuted.
In the legal observable shape, the parent deferred, not the child (12/12).
The super-import dependent correctly blocks the type-changing turn. Three
macro-edit probes showed the new expansion live but saved the old macro body;
the no-cache restart therefore also returns the old value. This extends
ACT-0970, since retired ([T2](#t2--macro-replacement-persistence)). The requested function control is
still owed. No permanent D1 test was added; the acceptance hold remains open.

### F1 and DV3 execution update (2026-09-25)

Test's two F1 guards are RED in two complete cache-target runs (56run,
54PASS/2FAIL). With main also importing b, the qualified-only cached a
returns99 where no-cache returns11 after a compatible insertion in b. With
main's import removed, the unchanged warm run fails resolving b's GOT; its
cold run succeeds. The six earlier CD-1 guards remain GREEN. The `arch`
reassessment (`.local/s122-callee-cache-reassessment-result.md`) attributes <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
both faces to missing consumption of the persisted `callees`, not to missing
information, and withdraws the `int.md` §7.6.1 carrier. Cell 2's
`enumeration-miss` class is ratified under
[remaining qualified-reference kinds](#remaining-qualified-reference-kinds--evidence-allocation-2026-09-25).

Both allocated DV3 shapes are GREEN: an edited test child imports a restored
declared child successfully, with and without a super import. The original
exemplar assertion lookup failure remains unreproduced outside its first
full-run observation; these smaller shapes do not establish its mechanism.

### Remaining qualified-reference kinds — evidence allocation (2026-09-25)

**Authority.** The governing requirements are these:

- `spec/08-modules.md` §8.5.4 edge 1: auto-load covers every position and
  symbol kind.
- The opening rule of [`int.md` §7.6](../../design/int/int.md#76-dependency-record-and-validity):
  a cached module restores only if every source it was derived from is
  unchanged.
- [Module caching §1 goals 1–2](../../design/backend/module-caching.md).

§7.6's "no carrier records it" and §7.6.1 are stale; `design`(int) owns that
repair. No new mechanism or semantics is approved.

**Question.** After the callee-consumption correction, does any other
qualified-reference kind still let a cached module restore stale, or fail to
load? Is the missing fact one that nothing records?

**Source reading** (QA, at `94486f24`; no build or run):

- `checker.rs::record_reference_target` adds a callee only for `Plain` and
  `TraitMethod` callables.
- `Ctor` (with its positional `tag`) and accessor origins record nothing.
  Type names, macro heads and mono-instance rechecks also record nothing
  (typecheck `AGENTS.md`).
- A re-exported name records only its terminal home.
- `drop_glue_symbol_name` mints glue under the demanding module, so an
  importer holds its own glue for a foreign type.

**Construction rules for every cell:**

- **Placement.** Every cell goes in the F1 section of `tests/cache.rs`.
  Cells are stdlib-free, run under `--run`, and use the legs of
  `edit_after_warm_restore`:
  - cold oracle;
  - warm arming: `a` restores, and the warm run behaves as the cold run;
  - a `--no-cache` control on the edited sources, which leaves the cache
    untouched;
  - the cached run, compared with the control by exit code and stdout.

  `--run` alone suffices, for the reason given at CL-B.
- **No callable path into the module under test.** `a` has no callable
  reference into that module. Consuming `callees` therefore cannot add the
  module to `a`'s record, and a RED as built predicts a RED after that
  correction.
- **Edge-supplied sibling.** This leg runs before the subject.
  - The module under test defines an unused `(defn anchor [] 0)` in both
    versions.
  - The sibling differs from the subject only in that `a` adds
    `(import [<module> [anchor]])`.
  - Expected: GREEN. That result rules out every stale mechanism except the
    absence of the module from `a`'s edges. Keep the sibling as a permanent
    leg.

| Cell | Dependency fact | Fixture: `before` → `after`, edit only the named module | Oracle; prediction as built |
|---|---|---|---|
| QR-1 first-hop re-export | `callees` holds the terminal home, not the module the spelling names | `main` imports `[a [g]]` and `[c [f]]` (`c` is loaded only by this import). `a`: `(defn g [] (r/f))`. `r`: `(export [c [f]])` → `(export [d [f]])`. `c` defines `f` = 11; `d` defines `f` = 99 | 99; predicted 11 (the record gains `c` after the correction; `c` is unchanged) |
| QR-2 constructor tag, value and pattern | Constructor references record nothing; the tag is positional | `b`: `(deftype T Lo Hi)` → `(deftype T Hi Lo)`, each with `(defn mk-hi [] Hi)` and `(defn code [t] (match t [Lo 1 Hi 2]))`. `a`: `(defn make [] b/Hi)` and `(defn classify [t] (match t [b/Lo 1 b/Hi 2]))`. `main` imports `[a [make classify]]` and `[b [mk-hi code]]` and returns `classify(mk-hi) + 10 × code(make)` | 22; the face tells which positions are stale: 11 (both), 12 (value only), 21 (pattern only) |
| QR-3 dotted accessor | Accessor and dotted-member references record nothing | `b`: `(deftype Box [:Int v :Int w])` with `(defn mk [] (Box 11 99))` → `(deftype Box [:Int w :Int v])` with `(defn mk [] (Box 99 11))`. `a`: `(defn g [bx] (b/Box.v bx))`. `main` imports `[a [g]]` and `[b [mk]]` and returns `(g (mk))` | 11; predicted 99 |
| QR-4 type-only | Type names record nothing; `a` mints its own glue for `b/T` | `b`: `(deftype T [:Int n])` with `(defn mk [] (T 7))` → `(deftype T [:String s])`, with `mk` building a heap-allocated `String`. `a`: `(deftype W [:b/T inner])` and `(defn g [:b/T t] :Int (match (W t) [(W _) 7]))`. `main` imports `[a [g]]` and `[b [mk]]` and returns `(g (mk))` | Exit 7 on both paths. The observable is the `[RC_STATS]` `allocs`/`deallocs` pair: predicted one fewer dealloc on the cached run |
| QR-5 qualified macro head | A macro use is not a callee, and a literal expansion names nothing in `b` | `b` defines a macro `m` whose expansion changes from 11 to 99 (shape of `s76_macro_availability::fq_macro_reference_expands_without_import`). `a`: `(defn g [] (b/m))`. `main` imports only `[a [g]]` | 99; predicted 11 |
| QR-6 constructor-only home, never loaded | Restore loads only edge targets | `d`: `(deftype K [:Int n])`. `a`: `(defn g [] (match (d/K 7) [(d/K n) n]))`. `main` imports only `[a [g]]`. The warm run is the observation and no edit is needed | Cold 7. Warm: unknown, and RED only if `a.o` binds something of `d` (the F1 cell 2 face). Run the sibling only if RED |

**Limits on individual legs:**

- **QR-2 and QR-3.** Use nullary constructors and scalar fields only. A stale
  tag or offset then produces a wrong value and never a payload read. Do not
  probe the memory-safety consequence: a wrong value already establishes the
  defect.
- **QR-4, edit direction.** Edit in the direction `Int` → `String` only. Stale
  glue then under-releases. The reverse direction would release an `Int` as a
  pointer.
- **QR-4, instrumentation.**
  - Set `CRANELISP_RC_STATS=1` on every run, cold included, so every object
    is compiled under the same codegen gate.
  - The assertion is a pair that differs only in cache use, which satisfies
    the marginal rule in `tests/AGENTS.md`. Use no absolute balance and no
    threshold.
- **QR-4, arming.** Two more checks apply:
  - the warm unchanged counts equal the cold counts;
  - the edited control allocates more than the unedited program, which proves
    the `String` is a real allocation.
- **QR-4, credit limit.** A GREEN protects nothing unless `a` releases the
  value. QA credits no QR-4 GREEN as protection.
- **QR-5.** Invalidate through source-file edits only.
  ACT-0970 (since retired) and the D1 hold remain separate.

**Leads held for `spec`; no cell until the user rules.** `sprint` routes each
question.

- **Mount-alias first hop.** Take `r.cc/f` written in a module that does not
  import `r`. §8.4.4 describes only downstream importers. §8.5.4 edge 2 and
  §8.6.6 step 2 do not settle whether an unloaded prefix module is
  auto-loaded.
- **Instance-mediated implementation dispatch.** This is `arch` falsifier 4.
  §5.11.1 makes an implementation visible through the import closure, and
  §8.5.4 edge 10 says auto-load is not an import. Neither says whether a
  qualified-only `d/K` brings `d`'s implementations into scope.
  - If the ruling is "no", the current acceptance becomes wrong-accept
    intake, not a cache observation.
  - If the ruling is "yes", QA allocates the cell.

**Classification after execution:**

- **RED with the sibling GREEN.**
  - Validity face: `class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleEdges`.
  - Load face: `class=enumeration-miss locus=src/process_form/cache_restore.rs::try_cache_hit_load`.
    The restore walk is a reach-set enumeration that omits a module the
    restored object binds. That ratifies F1 cell 2's class.
  - Both take `found=S122 owner=/dev`.
- **RED with the sibling also RED.** The mechanism is unattributed. Tag the
  face class, add a comment that names the unknown, and return the case to QA.
- **GREEN with the arming legs passing.** Keep the cell as a guard without
  `// defect:` and report it as GREEN.
- **Cold failure or an unarmable fixture.** This is not a cache observation.
  A spec-valid program that fails fresh is §8.5.4 intake: keep the minimal
  shape and report it. Do not force a result.

Trace every cell with
`// spec: design/int/int.md §7.6 — Dependency record and validity (<kind>; spec/08-modules.md §8.5.4 edge 1)`.

### F1 acceptance and QR classification (2026-09-25)

QA read the `design`, `dev`, `review` and `test` F1 results, their logs, and
the changed restore and record source. QA ran no build or test and edited no
test.

**Verdict: F1 is adequate as a bounded correction for qualified callable
references.** It does not close CD-1 or the cache-dependency class. `int.md`
§7.6 *Known gaps* 1 (the QR kinds) and 2–7 stay open.

| Condition | Class | Executed evidence | Judgment |
|---|---|---|---|
| F1 cell 1: validity (`artifact-underkey`) | Acceptance | RED for the intended reason in two runs: cached 99, uncached 11, arming GREEN. GREEN on the delivered source in `dev`'s full run and `test`'s cache-target run, with no assertion changed | Adequate |
| F1 cell 2: restore load (`enumeration-miss`) | Acceptance | RED for the intended reason: cold 11, then the unchanged warm run failed with `unresolved symbol: __cranelisp_got_b`. GREEN in the same two runs | Adequate; the only measurement of the restore walk |
| Callee-module set and index edges | Acceptance (module) | Four units RED → GREEN: every callable kind in both lives, a closure member linked only by a callee, `Unsettled` for an unloaded callee module, and an index edge from a real typecheck. Two preservation units GREEN before and after | Adequate. Limit: the decoded-table unit was never observed RED; F1 cell 2 measures that read end to end |
| No regression | Safety fence | Full suite: 6067 run, 6058 PASS, 9 FAIL, which is the before-set of 11 minus the two F1 cells. The `cache_dep_*`, restored-chain, DV3 and QR-6 cells and the `redefine` blocking units are GREEN | Adequate |
| Private boundary | Maintenance | No change to `crates/*/src` or `public-api.txt` against `293534ee`; new visibility is `pub(crate)`. `cargo check` and `--tests` are zero-warning | Adequate. Limit: no new clippy lint is graded by inspection of the changed sites, because no count exists at `293534ee`. That bears on the `dev` release gate, not on F1 behaviour |

`dev`'s two cache-target runs predate its final `cache_restore.rs` edit and
the module rename. The delivered source therefore has two cache observations:
`dev`'s full run and `test`'s run. `test`'s run kept the fail set, panic sites
and face values, but not per-leg output, so per-leg results rest on `dev`'s
full run over the same source.

**Residual: `callees` completeness.** It now gates cache validity and restore,
so a callable reference that typecheck does not record is served stale.

- Covered: every callable kind and life at the unit tier, and a direct
  monomorphic qualified call end to end. The QR cells measure the kinds
  `callees` does not carry.
- Asserted only: a qualified trait-method callee and a qualified call inside a
  generic template. The template life records the call, and the closure is
  transitive through `a`. Falsifier: either shape in `a` whose cached importer
  differs from `--run --no-cache` after an edit to `b`. It is not allocated,
  because no source reading shows an omission and the cell would add little to
  the unit matrix. Instance-mediated dispatch stays held for `spec` (above).

**Review advisory 1.**

- **Null-import target that is also a callee.** §7.6.1 requires the module to
  load. Source satisfies it: the callee walk applies no import filter, and the
  validity record already counts null imports as edges, so the exposure is a
  loud warm-run load failure, not stale service. The shape is ordinary. An
  alias-only import (`spec/08-modules.md` §8.3.6, for qualified access) is an
  `ImportNames::None` spec, which both import walks skip, so only the callee
  walk restores its target. F1 cell 2 cannot detect a later change that
  applies the import skip to callee modules, because its `a` has no import
  spec. One cheap cell earns its cost: FN-1.
- **Callee cycle.** Not allocated. Mutual imports are a compile-time cycle
  error, and whether mutual qualified-only calls compile fresh is unestablished.
  Establishing that is §8.5.4 fresh-path intake outside F1. Restore
  termination rests on the installed-module check that every restore
  dependency step and declared-child enrolment share. Falsifier: a cold-valid
  pair, `a` calling `b/f` and `b` calling `a/g`, whose warm run fails to
  terminate or differs from the cold run.

| ID | Class | Evidence | Expected and limits |
|---|---|---|---|
| FN-1: an alias-only import target reached by a qualified call restores | Safety fence for the §7.6.1 null-import rule. **Armed** | `test`'s cell `cache_alias_only_import_target_reached_by_qualified_call_restores_and_matches_uncached_run` in the F1 section of `tests/cache.rs`. It is F1 cell 2 with `a` replaced by `(import [(b bb) []])` and `(defn g [] (bb/f))`. Legs as cell 2: cold 11; warm arming hits `a` (trace-asserted) and behaves as cold, which is the discriminating leg; the `--no-cache` control gives 11 after the edit; the cached run matches the control | GREEN on every leg since the alias-only correction, in `dev`'s focused run and in the full run (`.local/s122-io-notice-dev-full.log`). A warm `unresolved symbol: __cranelisp_got_b` is F1 defect intake and reopens this acceptance. No planted-fault proof is owed: the warm leg's detection is its asserted restore of `a` plus an exit comparison with the cold run, and F1 cell 2 observed exactly that failure face RED before the F1 fix. Limit: FN-1's own warm failure face is predicted, not observed | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

FN-1 does not gate F1 acceptance. Source establishes present conformance, and
the fence protects later change.

**QR classification: measured.** QR-1 to QR-5 are RED with unchanged faces
under callee consumption in all four runs. Every panic is at the subject's
final cached-versus-uncached comparison (for QR-4, the `(allocs, deallocs)`
pair), so each edge-supplied sibling, arming leg and control passed. Each is therefore **RED with the sibling GREEN**, with a
validity face (`artifact-underkey`, `ModuleEdges`). QA's prediction stands
unrefuted.

- **Measured.** After `callees` is consumed, the module that a re-export first
  hop, constructor, accessor, type-only or macro-head reference depends on is
  still absent from the importer's dependency record, and restore serves the
  stale object. For QR-1 the absent member is the spelled re-exporter `r`; the
  terminal home `c` is now recorded.
- The approved carrier and its evidence are
  [qualified lookup dependencies](#qualified-lookup-dependencies--evidence-delta-2026-09-26).
- QR-4 remains a memory-safety exposure: the stale importer under-releases.
- QR-6 is GREEN: a constructor-only home that the object does not bind
  restores.
- Outside F1 and unchanged by it:
  `fq_type_only_reference_loads_its_module_on_a_fresh_compile` (a cold
  `wrong-reject`; [allocation](#fresh-fq-type-only-loading--evidence-delta-2026-09-25)).

**F1 items still open, none an evidence gate:**

1. The two F1 `fixed=S122` stamps are true only if they land with the `src/`
   correction. If that correction commits separately, `test` appends `/<sha>`.
2. `design`(int) marks F1 accepted in `int.md` §7.6.1 and §16.0 and in the
   `s122-closure.md` row.
3. `test` stamps the FN-1 cell `fixed=S122/bc675d86` and restates it as the
   armed fence ([alias-only correction](#alias-only-import-registration-fixme-0798--correction-adequacy-2026-09-25)).
4. The user accepts what ships at the Phase-5 checkpoint.

### Alias-only import registration (FIXME 0798) — correction adequacy (2026-09-25)

**Requirement** (unambiguous; no user ruling): `spec/08-modules.md` §8.3.6
registers the alias for qualified access; §8.6.6 step 1 resolves through it;
§8.5.4 loads the unloaded target. §8.3.7's no-loading rule governs only the
alias-less `[m []]`. Eager or lazy loading of the alias target is unspecified
and not pinned.

**Attribution: confirmed at the seam.** `handle_import`'s `ImportNames::None`
arm returned before the only fresh-path import-alias writer ran. `test`'s
executed controls refute the widened locus (an explicit-name alias resolves,
so 0798's S115 row 2 is not live) and exclude load order (the alias-only form
fails with `b` already loaded). `dev`'s Pass-0 module witness observed no alias
registered before the fix. Class `wrong-reject`; locus
`src/process_form/dependency.rs::handle_import`.

**Correction** (`bc675d86`, private to `src/`): one import-alias writer,
in `src/imports.rs` (named install_import_alias at that commit, and
renamed in S130), serves the named, name-less and restore
routes; the name-less arm registers the alias and still loads nothing.

| Condition | Class | Evidence | Judgment |
|---|---|---|---|
| Alias-only alias resolves a qualified call, whether or not the target is loaded | Acceptance | `tests/spec_08_modules.rs::alias_only_import_alias_resolves_qualified_call` (explicit-name control first; two subjects). RED for the intended face before the fix, GREEN after | Adequate |
| Registration without loading | Acceptance (module) | `process_form::tests::alias_only_import_registers_alias_without_loading`, keyed by the public `module_alias_key`. RED before, GREEN after | Adequate |
| Plain null import registers nothing and loads nothing (§8.3.7) | Safety fence | `null_import_does_not_load_its_module` (named-import control over a broken `b`) and `null_import_registers_no_alias_and_loads_nothing`. GREEN before and after | Adequate; never RED because no fault existed |
| No blanket qualifier acceptance | Safety fence | `undeclared_alias_qualifier_is_not_resolved_neg`. GREEN before and after | Adequate |
| Restore path parity | Safety fence | FN-1 (above), GREEN on every leg | Adequate |
| No regression | Safety fence | Full run over the committed Rust sources (all mtimes precede the run's end): 6079 run, 6071 passed, 8 failed. The failures are the five QR cells, the two fresh type-only cells and the since-repaired `citation_drift` citations | Adequate |

Independent `review`(src) passed the source with no blocking or required
source finding (`.local/s122-alias-review-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Verdict: adequate.** Limits, none gating:

- REPL and `--link` are not observed. All modes reach the same
  `handle_import`, so mode parity is structural, not measured.
- No cell asserts that an alias-only import binds no bare name. The arm
  returns before any binding is written.
- The alias key is still minted by the private `alias_key` (`int.md` §16.0
  residue, owned by `design`(int)).

**0798 disposition** (for its target role): asks 1 and 3 and the repair are
delivered. Ask 2's matrix reduces to what the single writer does not make
structural: the type-annotation column `:u/T`, allocated with
[fresh FQ type-only loading](#fresh-fq-type-only-loading--evidence-delta-2026-09-25),
and the bare-submodule alias target (lead R-A3 below). Nothing else
remains for 0798 to carry.

#### Review leads — candidates, not defects

Source readings from the alias review, none executed, none introduced by the
correction and none gating. Each needs `sprint` scheduling with the user
before any cell is written; a RED becomes defect intake.

- **R-A1 — qualified reference into a private submodule** (§8.2.3: other
  modules "MUST NOT … reference names in a private submodule"). Neither the
  name-less arm nor `drive_module_dep` appears to check §8.2.3; a direct
  `p.priv/f` seems to take the same route, so the alias adds a spelling, not a
  capability. Smallest probe: `p` declares `(mod- priv)`; a peer calls
  `(p.priv/f)` and must be rejected; control: `p` itself calls it and runs.
- **R-A2 — duplicate import alias overwrites** (§8.6.4: two import aliases
  binding one local alias "remain compile-time errors"). The writer is a plain
  insert, as it was before. Probe: `(import [(b u) [f]])` then
  `(import [(c u) [g]])` must be rejected; control: distinct aliases run.
- **R-A3 — bare-submodule alias target** (§8.11.2.1). The alias target is
  recorded as written, while the named-import bindings resolve
  current-module-relative. Probe: in `main` with `main/util.cl`,
  `(import [(util u) [f]])` then `(u/f)`; a top-level `util.cl` with a
  different `f` turns a wrong target into a wrong value. Control: the full
  path `(main.util u)`.
- **Run-dependent dependency-failure wrapping.** The same fixture
  (`fq_type_only_reference_loads_its_module_on_a_fresh_compile`) reported
  either the chained form (`module 'main' failed: … dependency 'a' failed`) or
  the direct form (`module 'a' failed`, with `a.cl`'s span 28..52 rendered as
  `main.cl:1:29`) across three runs. Both name the failed module and its
  error, so §8.5.4 edge 5 holds as far as observed; the span joins the
  retained dependency-location observation held for `spec`. Not allocated.

### Fresh FQ type-only loading — evidence delta (2026-09-25)

**Authority.** `spec/08-modules.md` §8.5.4 edge 1: a fully-qualified type
name in an annotation participates in auto-load, and an unresolved FQ type is
a resolution-layer `Type` gap. Edge 2 applies registered aliases; edge 3
makes a missing file a located error. Design guard: the public
`ResolutionGap::Type` contract, which int already consumes
(`process_form::tests::gap_target_module_type_names_module`). The approved
correction is a private typecheck producer; no API or schema change
(`.local/s122-remaining-arch-result.md` A2). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Attribution: the typecheck producer, `wrong-reject`.** `test`'s executed
controls show that loading `b` by an import or by any value reference makes
the same annotation resolve, and the face is the `QualifiedModuleUnknown`
display raised as a type error. `design`(typecheck) confirmed from source that
only the value path records the pending gap that `lift_error` promotes
(`.local/s122-fq-type-design-result.md`). The seam observation is unit row 1's <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
pre-fix RED. Falsifier: if that row shows the checker already returns the
`Type` gap, the loss is in int's lift or consumer and the locus moves to
`src/`.

**Coverage miss.** `spec_08_modules::fq_type_annotation_triggers_autoload`
claims the type trigger, but its body also references `shapes/Circle.r` and
`(shapes/Circle 9)` in value positions, which load `shapes` on their own. It
passed a non-conforming build. The one-module cell below isolates the type
trigger.

| ID | Condition; plausible wrong outcome | Class | Evidence | State |
|---|---|---|---|---|
| FT-1 | A `defn` parameter annotation `:b/T` alone loads `b` (exit 7); wrong: the "not loaded" type error | Acceptance | `spec_08_modules::fq_type_annotation_alone_loads_its_module`, named-import control first | RED before the fix (`test` log); GREEN in the integrated full run |
| FT-2 | In a dependency module, a `deftype` field and a parameter annotation each load `b`; wrong: one entry route still refuses | Acceptance | `cache::fq_type_only_reference_loads_its_module_on_a_fresh_compile` | As FT-1 |
| FT-3 | Through an alias-only import, `:bb/T` loads the alias target; wrong: the gap carries the spelled `bb` (`module 'bb' … not found`) | Acceptance | `spec_08_modules::fq_type_annotation_through_alias_only_import_loads_its_target`: control `(import [(b bb) [mk]])`, subject `(import [(b bb) []])`, each exit 7 | Subject RED before the fix, control GREEN; both GREEN in the integrated full run |
| FT-4 | An annotation in the entry module naming a module with no file is rejected at the reference site (§8.5.4 edge 3), naming the module, and terminates; wrong: silent acceptance of an unused function's annotation, a retry loop, or an unlocated (`at 0..0`) rejection | Safety fence | `spec_08_modules::fq_type_annotation_to_missing_module_errors_at_reference_site_neg`: `(defn h [:zz/T t] :Int 7)`, `:Int` control exit 7; subject non-zero, names `zz`, no `at 0..0`, within the default timeout | Location leg RED after the typecheck fix alone (`at 0..0`), as predicted; GREEN on every leg with the int reference-site repair, in the integrated full run |
| FT-U | The producer reports the gap only for an absent module, through the one projection | Acceptance (module) | `dev` unit rows below | Rows 1–3 and 6 RED before, all GREEN after; the negative legs failed under a planted record-every-failure fault. Observed in session, no log file |
| FT-L | The reference-site walk locates a gap under either spelling of its module: the written qualifier (a member-absent gap) and its alias substitution (an absent-module or `Type` gap); wrong: an alias-spelled member-absent reference reported `at 0..0` (review R1) | Acceptance (module) | `dev`(src) rows in `src/process_form/tests.rs`: `gap_reference_span_locates_alias_spelled_member_absent_value_gap` (the written leg), `gap_reference_span_resolves_alias_qualifier_for_type_and_value` (the substituted leg), and the two `…_neg_…` rows | R1 row RED before its fix (`left: ""`), GREEN after; planted faults detected by the impl-method-body, `Fn`-carrier and trait-reference rows. Logs in `.local/s122-fq-span-r1-dev-evidence/`; finding-scoped review passed | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**FT-4 location.** A `Type` gap reaches int with no span, so FT-4's location
depends on int's reference-site walk
([`int.md` §6.3.1](../../design/int/int.md#631-locating-a-gap-at-its-reference-site)),
which FT-L pins at the unit layer. FT-L has no e2e: the e2e shape for the
written leg reaches lead H1's load decision before any location is reported
([open leads](#open-leads-from-the-loading-group--candidates-not-defects)).
Revisit the e2e need when H1 is attributed.

**`dev` unit obligation** ([`typecheck.md` §7.3.1](../../design/typecheck/typecheck.md)),
beside `gap_on_missing_module_plain` in `form/tests.rs` unless noted. Rows 1–3
and 6 must be observed RED before the fix:

1. A `defn` parameter annotation `:some.mod/T`, with `some.mod` absent, returns
   `Gap(Type)` naming `some.mod` and `T`.
2. The same for a `deftype` field (the ADT route and its `&CheckState`
   threading).
3. Beside `gap_on_missing_module_via_alias`: `:r/T` with alias
   `r → real.target` and `real.target` absent; the gap names `real.target`.
4. Negative: `some.mod` present without `T` is a type error, not a gap.
5. `checker/tests.rs`, the projection: `QualifiedModuleUnknown` records
   `Type(module/name)`; `TypeNotFound`, `PrivateInaccessible` and `Ambiguous`
   record nothing; every returned error equals today's conversion.
6. An impl whose target type is `some.mod/T`, with `some.mod` absent, returns
   the same gap. The impl-target lookups return the same private failure, so
   this route is structural too; the row is its regression guard and the
   evidence that an impl head keeps its qualifier.

The projection is structural for every caller of the type-expression entries
and impl-target lookups: a bypassing `?` does not compile. A caller that
discards the type failure to try a trait reading is outside it; the two
annotation routes that do so now share one resolving step, evidenced
separately under
[annotation trait fallbacks](#annotation-trait-fallbacks-f-a-f-b--intake-and-allocation-2026-09-25).

**Completion criteria:**

- Pre-fix REDs are recorded for FT-1, FT-2, FT-3's subject, FT-4's location
  leg, unit rows 1–3 and 6 and the FT-L R1 row. Met.
- FT-1 to FT-4, FT-U, FT-L, every control and
  `fq_type_annotation_triggers_autoload` are GREEN. Met in the integrated
  full run.
- `cargo nextest run --no-fail-fast` fails only the five QR cells, and
  `public_api_relocations` passes with no `public-api.txt` changed. Met.
- The `dev` release gate is met for `cranelisp-typecheck` and `cranelisp`,
  and `review` of each touched surface reports no blocking finding. Met for
  both FT surfaces.
- After the commit: `test` appends `fixed=S122/<sha>` (handoffs below).

**`test` record handoffs.** Apply the tense corrections now; the stamps wait
for the commit (`<sha>` is that commit). Keep every `locus=` token as written.

- `tests/spec_08_modules.rs`, `fq_type_annotation_alone_loads_its_module`:
  - now: replace "The subject fails with the type error … nothing turns the
    unloaded type home into a load." with "Before the S122 correction the
    subject failed with the type error "module `b` referenced by `b/T` is not
    loaded", not the loader's module-not-found error: nothing turned the
    unloaded type home into a load."; delete "Which layer should is not
    attributed.";
  - after the commit: append ` fixed=S122/<sha>` to the `// defect:` line.
- `tests/spec_08_modules.rs`,
  `fq_type_annotation_through_alias_only_import_loads_its_target`:
  - now: "a gap that names the spelled `bb` instead of `b` fails as an unknown
    module `bb`" is a conditional wrong outcome and stays; "(§8.3.6)" is
    correct (alias-only import);
  - after the commit: append ` fixed=S122/<sha>`.
- `tests/cache.rs`, `fq_type_only_reference_loads_its_module_on_a_fresh_compile`:
  - now: "compiled fresh, the program is rejected with …" becomes "compiled
    fresh before the S122 correction, the program was rejected with …";
    "makes it compile" becomes "made it compile"; delete "The locus is
    provisional: which layer should turn the unloaded type home into a load
    is not yet attributed.";
  - after the commit: append ` fixed=S122/<sha>`.
- The FA-1 and FB-1 handoffs are with
  [their section](#annotation-trait-fallbacks-f-a-f-b--intake-and-allocation-2026-09-25).
- `tests/spec_08_modules.rs` null-import assertion messages in
  `null_import_module_resolves_all_names_via_explicit_imports` and
  `null_import_module_neg_unimported_name_is_undefined`: "spec §8.3.6" becomes
  "spec §8.3.7", matching their `// spec:` lines (the banner is already
  corrected).

**Owning record.** The REDs trace to this section and the user-approved S122
loading group. No action is needed while S122 carries the fix; a carry past
close needs one.

**Limits, not allocated:**

- REPL and `--link`: every mode reaches the same typecheck producer and int
  consumer. The agent validator and the generic worker translation render any
  gap as text (`worker.rs`), as they already do for value references.
- A type reference to a present but non-terminal module (spec §8.5.4 edges
  6–7; open item in `typecheck.md` §11). Not exercised by this correction.
- Warm restore of a type-only importer, reachable once it compiles fresh. Its
  object binds nothing of `b`, whose glue it mints itself, and QR-6's
  constructor-only analogue restores GREEN. Falsifier: an unchanged warm run
  of the FT-2 fixture that fails or differs from the cold run. Staleness after
  an edit to `b` is QR-4 under
  [qualified lookup dependencies](#qualified-lookup-dependencies--evidence-delta-2026-09-26).

#### Annotation trait fallbacks (F-a, F-b) — intake and allocation (2026-09-25)

**Authority; no normative question.** A single annotation name is a type if a
type candidate exists, otherwise a trait (§3.9.3). Qualified names resolve in
the named module, auto-loading it first (§8.6.1); an unknown module is a
compile-time error (§8.6.6 step 5), located at the reference when no file
exists (§8.5.4 edge 3). The obligation to load depends only on the module
being unloaded, not on the kind the name turns out to have, which can only be
known after loading. Both defects violate these rules under any reading of
edge 1's list of kinds, so no `spec` ruling is needed.

**Mechanism: confirmed.** Before the correction both trait fallbacks ran
after the type attempt failed and took `tref.module` as the trait home as
written, with no §8.6.6 resolution. The value route (`infer_annotate`) did so
directly; the parameter route did so after `register_defn_signature` gated
the fallback on the **bare** name resolving as a trait. The FA-1 and FB-1
controls discriminate it: adding a same-spelled bare `Tr` turns FB-1's
located unknown-module rejection into an acceptance. The correction is one
crate-private step, `checker.rs::resolve_annotation_trait`, that both routes
call, and it resolves the reference as written through `resolve_trait`
([`typecheck.md` §7.3.2](../../design/typecheck/typecheck.md#732-type-or-trait-annotations)).
No public API, `ResolutionGap` or schema changed.

| ID | Condition; plausible wrong outcome | Class | Evidence | State |
|---|---|---|---|---|
| FA-1 | A value annotation `:zz/T t`, with no `zz.cl`, is rejected, names `zz` and is located (§8.5.4 edges 1 and 3; §8.6.6 step 5); a value annotation `:b/Tr t` naming a trait in an unloaded, present `b` is accepted (§3.9.3). Wrong: the first is accepted (F-a); a fix rejects the second or forces the type reading | Acceptance; defect repro `class=wrong-accept locus=crates/cranelisp-typecheck/src/infer.rs::infer_annotate found=S122 owner=/dev` | `spec_08_modules::fq_value_annotation_neg_missing_module_rejected_unloaded_trait_accepted`: control `:Int`, exit 7; subject A `:zz/T`, non-zero, names `zz`, no `at 0..0`; subject B `:b/Tr` with `b` not imported, exit 7 | Subject A RED before the fix (accepted, exit 7), control and subject B GREEN (`.local/s122-annotation-fallback-test-run1.log`); every leg GREEN in the integrated full run. The location leg discriminates only once subject A is rejected | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| FB-1 | A parameter annotation's qualified trait resolves in the named module (§8.6.1, §3.9.3). Wrong: a same-spelled bare trait captures `:zz/Tr` so a missing module is accepted, or a trait reachable only by qualification is rejected | Acceptance; defect repro `class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/program/register.rs::register_defn_signature found=S122 owner=/dev` | `spec_08_modules::fq_param_trait_annotation_resolves_in_named_module_neg_not_captured_by_bare_trait`: subject 1 adds a local `Tr` to control 1 (`:zz/Tr`, no `zz.cl`), both rejected naming `zz`; subject 2 omits control 2's `(import [b [Tr]])` from `:b/Tr`, both exit 7 | Subject 1 RED (accepted) and subject 2 RED (``unknown type `Tr` (from module `b`)``) before the fix, both controls GREEN, as predicted (same log); every leg GREEN in the integrated full run |
| FU | The shared step takes the trait reading only when the reference resolves as a trait, at its canonical home; otherwise the type failure is the form's failure | Acceptance (module) | `dev` cells U1–U6 in `crates/cranelisp-typecheck/src/form/tests.rs` (`type_or_trait_*`; table in `typecheck.md` §7.3.2): absent module gaps on both routes (U1, U2), qualified and alias-spelled traits resolve at the target home (U3–U5), a present module without the member is a type error, neither a gap nor an acceptance (U6) | All six RED before the fix (`.local/s122-annotation-fallback-dev-prefix-units.log`), GREEN after (`…-postfix-units.log`). U6 was predicted GREEN; it was RED because the unresolved-home fallback also accepted `:b/X` for a present `b` without `X`. The same correction repairs it, and U6 is its discriminating cell | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **Layer.** FA-1 and FB-1 are the permanent e2e guards, because the defects
  are observable end to end on the edge-1 contract FT-4 fences; FU pins the
  shared step. U6's face needs no e2e: with `b` loaded, no gap or int
  consumer is involved and the unit cell observes the whole failure. With `b`
  present but unloaded, the path is the load-and-retry FA-1 subject B
  exercises followed by U6's check; that composition is not observed end to
  end. REPL and `--link` stay unallocated for the reason given for FT-1 to
  FT-4.
- **Detection sequence.** An executed RED for the predicted reason, logged
  before the fix, establishes each cell; the test and the fix land in one
  change-set (root `AGENTS.md` §Testing). A separate RED-only commit is not
  required.
- **Scope.** Trait-only positions, a renamed trait import and the other
  [open leads](#open-leads-from-the-loading-group--candidates-not-defects)
  are outside this correction.

**`test` record handoffs.** Apply once the change-set is committed (`<sha>`
is that commit); keep every `locus=` token as written. The FA-1 and FB-1
comments carry no present-tense failure, so nothing changes before then.

- `fq_value_annotation_neg_missing_module_rejected_unloaded_trait_accepted`
  and
  `fq_param_trait_annotation_resolves_in_named_module_neg_not_captured_by_bare_trait`:
  append ` fixed=S122/<sha>` to each `// defect:` line.

#### Open leads from the loading group — candidates, not defects

None is executed, allocated or accepted as a residual. Each becomes intake when
a failing cell of its shape exists; scheduling a cell is `sprint`'s.

- **H1 — member-absent load decision follows the written qualifier.** With
  alias `z → zz`, `zz` loaded and lacking `f`, `(z/f 1)` records
  `SymbolTypechecked(z/f)`; int then drives a module named `z` instead of
  reporting "module 'zz' has no member 'f'" (§8.5.4 edge 4; §8.6.6 step 1).
  Source-derived by `design`(int); candidate owners are the typecheck
  producer's member-absent arm and int's gap arm. FT-L's e2e waits on it.
- **Child-probe gap after a private absolute hit.** When the absolute probe
  returns `PrivateInaccessible`, `lookup` surfaces the child probe's gap for
  `<current>.<qualifier>`; neither spelling matches it, so the location is
  `SYNTHETIC`. Whether the reported error is edge 9's private-access error is
  unexecuted.
- **Qualified trait in an impl trait or constraint slot** naming an unloaded
  module. §8.6.1 requires the load for every kind of name. The impl
  constraint slot returns a located error with no gap. The stacked-bound
  position is a confirmed defect under
  [lookup leads](#source-read-lookup-leads--classification-2026-09-26). The as-written
  trait spelling is now composed in two places (`impl_check.rs` and
  `resolve_annotation_trait`), with `resolve_bound_param` a third reader
  ([`typecheck.md` §11](../../design/typecheck/typecheck.md#11-open-design-items)).
- **Trait through a renamed import** (`spec/08-modules.md` §8.3.5). Both
  type-or-trait routes and the bare arm of `resolve_bound_param` pair the
  resolved home with the spelled name, an identity that may not exist; recorded
  in the same `typecheck.md` open items.
- **A-1 — HKT impl heads drop the qualifier** in the primitive-name check and
  the arity kind-check (`traits/impl_check.rs`); wrong outcome: a kind check
  against a same-named local type, or none (`typecheck.md` §7.3.1).
- **A-3 — the two type resolvers name an intrinsic differently**; no
  divergence found (`typecheck.md` §7.3.1).
- **Module maintenance, not QA leads:** typecheck review A-2 and A-4, and
  the fallback review's A-1 (U6 asserts the `TypeError` variant, which
  discriminates, but not the location or member name its name promises), for
  `dev`(typecheck); int re-review A4 and A5 (two `src/process_form/tests.rs`
  comments that still state the substituted-only match rule) for the next
  `dev`(src) visit.

#### Adequacy (2026-09-25)

Evidence is judged on the uncommitted tree. The integrated full run
(`.local/s122-annotation-fallback-dev-full.log`, started after the last source <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
change) ran 6103 tests: 6098 passed and 5 failed, the five QR cells only.
`public_api_relocations` passed and no `public-api.txt` changed.

| Condition | Judgment |
|---|---|
| FT-1 to FT-4, FT-U, FT-L | Adequate. Pre-fix REDs are logged, every leg is GREEN in the full run, and the typecheck review and the int finding-scoped re-review report no blocking finding |
| FA-1, FB-1, FU | Adequate. Pre-fix REDs are logged, every leg is GREEN in the full run, and `review`(typecheck) passed the shared step with no blocking finding |
| No regression | Adequate: only the five QR cells fail |
| §8.5.4 edge 1 for annotations | Evidenced for parameter, `deftype`-field and value annotations, including alias-only spellings and qualified traits in the two type-or-trait routes. Not evidenced for trait-only positions (open lead) |

## REPL execution notice for `IO` expressions — evidence delta (2026-09-25)

**Authority.** [`repl/spec/01-display-format.md` §1.2.1](../../repl/spec/01-display-format.md#121-io-expression-results):
the REPL executes an `IO a` expression automatically. It prints the exact line
`Executing IO…`, then the action's platform output, then the payload under
`a`. A non-`IO` expression prints no notice. Batch output never contains it.
[`spec/10-io.md` §10.6.2](../../spec/10-io.md) and the `IO` row of
[`spec/12-runtime.md` §12.9.1](../../spec/12-runtime.md) defer to that REPL
requirement.
[`repl/spec/03-slash-commands.md` §3.7](../../repl/spec/03-slash-commands.md)
applies the same order to `/mem <expr>`. This requirement supersedes the
`IO` envelope display; its conditions and cells are retired.

**Design guard.** [`design/int/io-integration.md`](../../design/int/io-integration.md)
§1.1: one site in `pipeline::execute_compiled_expr`. From the same `is_io`
that selects forcing, the notice is written to process stdout and flushed
before `cranelisp_run_program`. `--run` and `--link` do not reach that site.
The "stdout" and "flushed" parts of the conditions below trace to this guard,
not to the spec.

| Id | Cell | Observable | Plausible wrong outcome discriminated | Class |
|---|---|---|---|---|
| IOT-1 | `tests/spec_10_io.rs::repl_pure_int_result_prints_io_notice_then_payload` | `(Pure 42)`: exactly one notice line, then `:primitives/Int 42`; neither `primitives/IO` nor `IO.Pure` | No notice; notice after the payload or on the payload line; ASCII `...`; envelope display | Acceptance |
| IOT-2 | `…::repl_pure_string_result_prints_io_notice_then_payload` | `(Pure "hello")`: notice, then `:primitives/String "hello"` | The heap payload path diverges | Acceptance |
| IOT-3 | `…::repl_bind_pure_lambda_result_prints_io_notice_then_payload_without_double_free` | `(bind (Pure 42) (fn [x] (Pure x)))`: notice, then `:primitives/Int 42` | Notice keyed on a literal `(Pure …)` form rather than the type; the S61 double free | Acceptance |
| IOT-4 | `…::repl_io_notice_precedes_effect_output_neg_not_on_pure_defn_or_lookup_turns` | One `PrimitivesOnly` session with the stdio platform: a pure call, a `defn` whose body prints, the bare name `print`, then `(print "iot-probe")`. Exactly one notice; `:primitives/Int 3` < notice < `iot-probe` < `:primitives/Int 0`; `iot-never` absent | Notice written after execution or unflushed; notice on a pure, definition or lookup turn; notice keyed on a displayed type that mentions `IO`; duplicated notice; no effect | Acceptance (positive and negative) |
| IOT-5 | `tests/repl_introspection.rs::mem_with_io_expr_prints_notice_then_payload_then_delta` | `/mem (Pure 42)`: one notice < `:primitives/Int 42` < the `; delta:` line | `/mem` bypasses the notice site; delta before the payload | Acceptance |
| IOT-B | `tests/output_equivalence.rs`, all cells | Unstripped `--run` and `--link` stdout equals the REPL effect stream | Notice leaks into batch output; an effect runs twice | Acceptance (batch negative); safety fence (effect once) |

**Maintenance check.** `tests/helpers/e2e.rs::strip_repl_chrome` drops a
line exactly equal to `REPL_IO_NOTICE` from the REPL leg only. Without it,
every `run_through_all_modes` REPL leg would fail on the notice. Only the
unstripped batch legs give IOT-B its authority.

**`dev` module evidence** (`src/pipeline.rs`, `src/repl/format.rs`):

- `write_io_execution_notice` writes exactly one notice line and flushes after
  the write when `is_io`.
- It writes zero bytes when `!is_io`.
- `io_execution_notice_line` is byte-identical to the spec text, with colour
  off and on.

**Adequacy (2026-09-25): adequate.**

- **Detection.** IOT-1 to IOT-5 were RED before the correction, each at its
  notice-count assertion (`.local/s122-io-notice-test-run1.log`: 278 run, 5 <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  failed). They are GREEN on the delivered source
  (`.local/s122-io-notice-dev-targets.log`: 278/278, including all 12 <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `output_equivalence` cells).
- **Full suite.** `.local/s122-io-notice-dev-full.log`: 6079 run, 6071 <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  passed, 8 failed, 1 skipped. The three module tests pass.
  - Seven failures are defect guards outside this change: the five
    [QR cells](#f1-acceptance-and-qr-classification-2026-09-25) in
    `tests/cache.rs`, `fq_type_only_reference_loads_its_module_on_a_fresh_compile`
    and its one-module reduction
    `tests/spec_08_modules.rs::fq_type_annotation_alone_loads_its_module`.
    Each fails in a batch `--run` leg, which never reaches the notice site.
  - `citation_drift` failed on four citations of the retired cell names:
    three in §1.2.1 and one in this record. This record and the §1.2.1 band
    now repair them.
  - No failure is a notice-only expectation update, which matches the
    census's prediction of zero.
- **Review.** Independent `review`(src) accepted the delivered source with
  no blocking or required finding.

**Limits:**

- The negative legs of IOT-4 and the zero-bytes module test were never
  observed RED, because the product emitted no notice before the correction.
  Their detection rests on the count and position assertions, which the
  outside-product predicate replica rejected for a notice on the pure,
  definition and lookup turns.
- IOT-B's batch negative is observed only through `output_equiv_*`, whose
  `// spec:` lines cite §10.6.3, not §1.2.1.
- For a non-`IO` `/mem <expr>`, the order of result and delta line is not
  asserted. `mem_with_expr_emits_signed_delta_line` checks only that both are
  present.
- Evidence covers only a piped session. A terminal session uses the same
  stdout write and flush.
- Not allocated, each unobserved:
  - a trapping IO action;
  - an `IO`-typed compile error;
  - multi-form lines, which the spec leaves open;
  - agent submit;
  - the design-accepted degraded-startup residual.

## Qualified lookup dependencies — evidence delta (2026-09-26)

**Authority.**

- The user's approval of the exact API and schema, and of module-wide
  insert-only maintenance
  ([sprint record](../../sprints/archive/sprint-122.md#lookup-dependency-implementation-approval--2026-09-26)).
- The boundary design, [interfaces §Qualified lookup dependencies](../../design/arch/interfaces.md#qualified-lookup-dependencies):
  the recorded modules are validity edges, not load edges.
- The opening rule of [`int.md` §7.6](../../design/int/int.md#76-dependency-record-and-validity).
- [Module caching §1](../../design/backend/module-caching.md) goals 1–2, and
  `repl/spec/14-file-watching.md` §14.7: unchanged modules keep their cached
  objects.

The producer census belongs to `design`(typecheck). `design`(int) settled the
rewritten-restored-module rule in
[`int.md` §7.6.2](../../design/int/int.md#762-lookup-dependencies): the
rewritten entry is deferred, then dropped, and the earlier entry remains.
Every condition below also holds under the rejected own-record alternative.

**Baseline.** In `.local/s122-annotation-fallback-dev-full.log`, 6103 tests <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
ran: 6098 passed, 1 was skipped, and 5 failed. The failures are QR-1 to QR-5.
Their pre-fix REDs are recorded under
[F1 acceptance](#f1-acceptance-and-qr-classification-2026-09-25).

| ID | Condition; plausible wrong outcome | Class | Lowest layer and owner | Before the fix (observed unless stated) |
|---|---|---|---|---|
| LD-1 | QR-1 to QR-5 pass on every leg. Wrong: any kind that stays unrecorded, or any recorded member that validation cannot read (the warm arming leg then misses `a`) | Acceptance | Existing `tests/cache.rs` cells, unchanged | RED, recorded |
| LD-2 | Re-export chain: `a` writes `r1/f`; `r1` re-exports `f` from `r2`; `r2` re-exports it from `c` (11), and the edit changes that to `d` (99). Only `r2` is edited. Wrong: the lookup member is kept as a leaf and its own edges are not walked, or only the terminal is recorded | Acceptance | New e2e cell (`test`) using the QR helper. The anchor sits in `r1`, so the sibling's `a` imports `[r1 [anchor]]` and has a declared edge | Subject RED: cached 11, uncached 99; the trace hits `a` and `c`. Sibling GREEN |
| LD-3 | A REPL rewrite of a restored module keeps its recorded dependencies, and the result is not a perpetual miss. Wrong: restore, the concrete conversion or REPL publication drops the restored set, and the rewritten entry then restores stale | Acceptance | New e2e cell (`test`) over the QR-1 fixture; legs below | Subject RED through the rewrite-written entry: cached 11, uncached 99. Sibling GREEN, and its unchanged run after the rewrite hits `a` |
| LD-4 | A warm run does not load a module that is a lookup dependency only. Wrong: the restore walk consumes the set, as the withdrawn proposal did | Safety fence | A warm-leg assertion added to QR-1 (`test`). The subject's warm run has no `cache hit (.meta valid) for r`; the sibling's warm run has one, which proves the observation fires. Assert it before the final comparison | GREEN on both legs: the sibling's warm run hits `r`; the subject's does not |
| LD-5 | Unchanged sources hit the warm cache for the spellings that no existing trace leg covers: a compiler-owned qualifier (`primitives/…`), the module's own qualifier, and a declared child reached as `child/f`. Wrong: a member that validation cannot resolve gives a perpetual miss, which no behavioural oracle can see | Safety fence | New cold→warm e2e cell (`test`). The warm run hits `a` and the child and behaves as the cold run | GREEN: exits 5 cold and warm; the warm run hits `a` and `a.util` |
| LD-6 | A macro head's module stays recorded when a later form gaps after expansion. Wrong: a continuation holder drops the attempt's set | Acceptance | QR-5 extended with a later reference to an unloaded `e` (`test`). Armed once by `dev`(src): with the resumed set seeded empty, QR-5 is RED and LD-7 GREEN | Subject cold and warm legs GREEN; edit leg RED: cached 11, uncached 99. Sibling GREEN. The carry itself has no pre-fix state; the arming control observes it |
| LD-7 | A qualified reference in a macro clause body keys the defining module. Wrong: the checkpoint publishes without `clause_staging`'s lookup dependencies | Acceptance | New e2e cell (`test`), with a re-export hop in the clause body; module row I7 | Subject warm leg hits `a`, so the cell is armable; edit leg RED: cached 11, uncached 99. Sibling GREEN |
| LD-8 | An expression turn and the `/quit` persist of a restored module keep a sound warm hit, and a later lookup edit is not served stale. Wrong: a perpetual miss, a retained entry that serves a broken rewritten artefact, or a rewrite that loses the restored set | Acceptance | New e2e cell (`test`); legs in §"LD-8 legs". Armed once post-fix by the session's `manifest entry for a deferred: r unsettled` trace line | Legs 1–3 GREEN, with `a.cl` byte-identical after the session; leg 4 RED: cached 11, uncached 99; leg 5 unreached |
| LD-T | Types carrier rows, listed below | Acceptance (module); T4 is a safety fence | `dev`(types) | T1–T5 GREEN; each planted fault turned one witness RED (`.local/s122-lookup-types-dev-faults.log`). The T5 fallback row went RED under the planted `lookup_module: None`, with the canonical module unchanged, and GREEN restored (`.local/s122-lookup-types-r1-fault.log`, `.local/s122-lookup-types-r1-green.log`) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| LD-C | Typecheck producer rows, listed below | Acceptance (module) | `dev`(typecheck) | All 16 census rows recorded `[]` before the producer (`.local/s122-lookup-typecheck-dev-mid.log`); GREEN after (`.local/s122-lookup-typecheck-dev-unit.log`) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| LD-I | Int consumer and macro-producer rows, listed below | Acceptance (module) | `dev`(src) | I1 (both rows), I2, I3, I4 (alias), I5 (unsettled), I6 and I7 RED before wiring; the bare-head, restored-member, I8 and I9 rows GREEN (`.local/s122-lookup-int-dev-red.log`) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| LD-M | `CACHE_SCHEMA_VERSION` moves from 29 to 30, and the existing schema-refusal cells stay GREEN. `public_api_relocations` passes against the regenerated types baseline, whose diff is exactly the three approved lines | Maintenance | `dev`(backend) and `dev`(types). The user confirms the baseline under the existing gate | The bump turned `schema28_identity_cache_refused_rebuilt_and_reused_warm` RED on its epoch pin, not its refusal logic (`.local/s122-lookup-backend-dev-schema.log`). `test` now reads the stamped schema from the binary (`.local/s122-lookup-oracles-test.log`). The version gate already refuses a schema-29 sidecar, so no schema-29 leg is allocated | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**LD-3 legs.**

1. Cold `--run`.
2. A REPL session in the same directory. It imports `a`, and the trace shows
   that `a` restored. It then runs `/mod a`, defines an unrelated `h` and
   quits. `a.cl` now contains `h`.
3. Edit `r`. A `--no-cache` control, which leaves the cache untouched, gives
   99. The cached `--run` matches it.
4. An unchanged `--run` hits `a`.

The sibling adds `(import [r [anchor]])` to `a`. After leg 2 it runs an
unchanged `--run` that hits `a`, which proves that the rewrite wrote a
restorable entry. The subject must not run between legs 2 and 3.

The sibling arms the cell: its unchanged run after the rewrite hits `a`.
After the fix, the subject's defining turn defers and drops its entry.
The cached run on the edited sources rebuilds `a`, and the next unchanged
run hits it.

**LD-8 legs.**

1. Cold `--run` of the QR-1 fixture.
2. A REPL session restores `a`, runs `/mod a`, evaluates a pure expression
   and quits. Assert the trace hit and that `a.cl` remains byte-identical.
3. An unchanged `--run` exits 11 and hits `a`.
4. Edit `r`; the cache-preserving `--no-cache` control exits 99 and the cached
   run matches it.
5. An unchanged `--run` exits 99 and hits `a`.

The sibling supplies the import edge as in LD-3. Before the fix, legs 1–3
pass and the subject fails at leg 4 (cached 11, uncached 99). Post-fix arming
quotes the subject session's `manifest entry for a deferred: r unsettled`
trace once; it is not a permanent implementation-specific assertion.

**Module rows.**

- **`dev`(types).**
  - T1. The recorder ignores the table's own path, and duplicate records
    collapse.
  - T2. Both publish funnels union the staged set into the live set. A live
    member that is absent from staging survives.
  - T3. `into_concrete` and `Clone` carry the set. `new_with_params` starts
    it empty.
  - T4. A serde round trip preserves the set. A sidecar without
    `lookup_dependencies` fails to decode; an empty default would under-key.
  - T5. `Resolved.lookup_module` names:
    - the alias target, not the alias;
    - the spelled re-export hop, not the terminal home;
    - the child, for a child-relative spelling;
    - the absolute module after a child-probe miss, not the child candidate.

    - the ancestor, when a descendant qualifies the ancestor's private
      binding and resolution takes the direct-lookup fallback in
      `resolve.rs` (review R1). The canonical module is the ancestor too.

    It is `None` for a bare name, including a prelude fallback, and for a
    qualified spelling of the current module.
  - **Detection.** No pre-fix state exists. Observe T2 and T4 failing once,
    against a replace-on-publish variant and a defaulted-field variant
    respectively, and then revert. Observe the fallback row failing once with
    `lookup_module: None` planted at the fallback's `Resolved` literal, then
    revert.
  - The fallback row is a module extension of T5. It adds no `test` cell and
    no separate gate. `qa` consumes its planted-fault log at adequacy and does
    not request a re-review for it.
- **`dev`(typecheck).**
  - Each route in the design's census has one row. After a successful check,
    the cluster's staging holds the answering module. The plain row proves
    that the route reaches the one recording seam.
  - Alias substitution is single-sourced in the types resolver (T5, first
    bullet), so an alias row is required only for each distinct path by which
    a spelled qualifier reaches the seam: the value path, type resolution,
    step R, the stacked bound and the pattern walk. The value constructor and
    `b/T.C` share the value path. The `deftype` field shares type resolution.
    The impl target passes its spelling to the seam unchanged
    (`traits/type_resolve.rs::impl_target_head_spelling`).
  - A `(mod q)` declaration installs the alias `q → <current>.q`, so a
    declared child is reached through alias substitution. The child-relative
    rows observe the walk's own child candidate, which R-1 below classifies.
  - The dotted member core has no qualified reading and is not a family. A
    bare `T.C` resolves through an import, which is a declared edge.
  - Observe every row RED before the producer is wired.
  - The census is the falsifier's enumeration. A route missing from it is
    graded as asserted. Falsifier for a shared-path grade: a successful
    cluster whose aliased spelling of a census route leaves the staging set
    without the alias target while its plain spelling records it.
- **`dev`(src).** I1–I9 are the unit rows in
  [`int.md` §7.6.2](../../design/int/int.md#762-lookup-dependencies), in order:
  - I1: the union, including from a decoded table;
  - I2: the lookup-only closure;
  - I3: the index worker;
  - I4: alias-qualified and bare macro heads;
  - I5: an unloaded member is unsettled, and a restored member settles
    without loading its lookup members;
  - I6: the carry;
  - I7: the checkpoint;
  - I8: a failed check publishes nothing;
  - I9: `/expand`.

  Observe I1, I3, I4, I6 and I7 RED before wiring. I8 and I9 are safety
  rows with no pre-fix state. Forms and the set cross every continuation
  holder as one value. The restore walk has no unit tier; LD-4 measures it.
  Arm LD-6 once by seeding the resumed dependency set empty: QR-5 must fail
  while LD-7 stays GREEN, then revert the fault.

**Completion criteria.**

- `test` logs the pre-fix results before any consumer lands. Met:
  - LD-2 and the LD-3 subject are RED for the predicted reason, with their
    siblings GREEN, and LD-4 and LD-5 are GREEN
    (`.local/s122-lookup-test-cache-target.log`); <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - LD-6 and LD-7 subjects are RED with siblings GREEN, and LD-8 is RED at
    leg 4 only (`.local/s122-lookup-int-test-cache.log`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- After implementation:
  - LD-1 to LD-8 pass on every leg;
  - the LD-6 arming control is observed and the LD-8 deferral trace quoted;
  - the module rows pass, with the REDs stated above logged;
  - `cargo nextest run --no-fail-fast` has zero failures;
  - LD-M holds.
- The `dev` release gate is met on each touched surface, and `review` of each
  surface reports no blocking finding.
- `test` then marks the QR-1 to QR-5, LD-2, LD-3, LD-7 and LD-8 `// defect:` lines as
  fixed (`artifact-underkey`, `ModuleEdges`, found in S122, owner `/dev`),
  using the commit's SHA.

**Limits, not allocated.**

- `--link` and the REPL for QR-1 to QR-5 are not observed separately. They
  use the same record builder and restore walk.
  - Fresh and warm `--link` link different objects; nothing binds a
    lookup-only module.
  - Falsifier: a warm `--link` that fails or differs where `--run` agrees.
- A watcher reload recompiles onto the existing table and unions into its
  set. A dependent re-check of a restored module with an unloaded lookup
  member defers and drops its entry. The earlier record holds the changed
  dependency's older hash, so the module misses. Neither path is observed
  separately.
  - Falsifier: a restored module rewritten by a dependent re-check, with an
    unloaded lookup member, restores stale in the next session after that
    member changes.
- A spurious member left by a redefinition or a failed turn costs a miss,
  never stale service. This follows from the approved insert-only rule.
- Instance-mediated dispatch stays held for `spec`.
- Selective reuse is deferred to
  [ACT-0992](../../sprints/actions/ACT-0992-optimisation-aware-cache-invalidation.md).
- No spec band changes here. The LD conditions trace to design; §14.7 is
  revisited at adequacy.

- The eval and redefinition retry loops carry the same continuation value
  as the pool worker, which LD-6 measures. They are not observed separately.
  Falsifier: a REPL turn expands an FQ macro head, gaps on an unloaded module,
  and the next session serves the old expansion after the head's macro changes.

#### Adequacy (2026-09-26)

**Verdict.** Every allocated LD condition and the LB/LP cells are met on the
uncommitted tree below. The evidence is adequate for the allocated
conditions. Every surface review reports no blocking finding; `review`(src)
reports no required finding either. This is not phase acceptance. The user confirmed the generated baseline on
2026-09-26; the change remains uncommitted.

**Tree.** The full run is `.local/s122-lookup-int-dev-full.log` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
(sha256 `8f20d11a…6c72`): 6144 run, 6144 passed and 1 skipped, in 213.5 s. No
source file changed after it except comment corrections. The root then applied:

- the backend R-1 wording at the constant's rustdoc
  (`crates/cranelisp-backend/src/cache/mod.rs`), a doc-only diff against
  `HEAD` apart from the value 30 that the run tested;
- the P4 comment in `crates/cranelisp-typecheck/src/form/tests.rs`. Reversing
  that one comment restores the tested hash `09c7732b…`.

The LB-1 comment citation was subsequently repaired without changing executable code. Every other source file hashes to its dev and review record.

| Condition | Evidence |
|---|---|
| LD-1 to LD-8 | All `tests/cache.rs` cells GREEN in the full run. LD-4 is inside QR-1. The LD-6 arming control ran with the resumed set seeded empty: QR-5 was RED (cached 11, uncached 99), LD-7 GREEN and I6 RED. The fault was then reverted (`.local/s122-lookup-int-dev-ld6-fault.log`). The LD-8 subject session printed `manifest entry for a deferred: r unsettled`, and legs 3–5 exited 11, 99 and 99 (`.local/s122-lookup-int-dev-ld8-trace.log`) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| LD-T | T1–T5 and the fallback row GREEN; the planted faults are recorded in the LD-T row |
| LD-C | Census and negative rows GREEN. The R-2 criterion is met |
| LD-I | I1–I9 GREEN. I7 asserts membership, because clause bodies also record the compiler-owned `macros`, which the consumer filters. It was `[]` before wiring, so it still discriminates |
| LD-M | Schema 30; tripwire at 30; the schema-refusal cells and `public_api_relocations` GREEN; types baseline +3/−0, matching the packet |
| LB-1, LB-2, LP-1 to LP-3 | GREEN. The LB-1 oracle repair landed before the typecheck fix |

**Remaining before delivery.**

- The user confirmed the types baseline diff on 2026-09-26; that gate is satisfied.
- `arch` confirmed review(src) A3 on 2026-09-26: the changed root-crate
  items have no inter-crate consumer and require no additional API gate.
- The correction was committed at `56e4d2e1`. The `fixed=S122/56e4d2e1`
  marking of the QR-1 to QR-5, LD-2, LD-3, LD-7, LD-8 and five LB/LP
  `// defect:` lines is still owed; it is item T5 of the
  [post-checkpoint `test` visit](#post-checkpoint-qa-batch--db-1-r1-v-ld-9-and-citation-pass-h1h4-2026-09-26).

**Evidence limits.**

- The `dev` clippy gate for `src/` compares by reading each site. No
  pre-change count was captured.
- `crates/cranelisp-exe-bundle` was not gated; it was not touched.
- The eval and redefinition continuation holders remain asserted, as the
  limit above states. The pool-worker holder is measured.
- The LD-6 fault run and the LD-8 deferral trace ran on source that preceded
  the last edits to `src/scheduler.rs`, `src/process_form.rs` and its tests,
  made between 10:51 and 10:52 (review(src) A1). The only lints `dev` reports
  fixing there are in a test helper and a parameter allow. The LD-6 planted
  site is unchanged. The full run on the final bytes passes QR-5, LD-7 and
  every LD-8 leg. Root subsequently re-observed the deferral on the final
  binary, with all LD-8 legs passing; `.local/s122-lookup-ld8-final-trace.log` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  records the binary hash, unchanged cache hit, edited re-export rebuild and
  subsequent warm hit. This resolves the trace timing limit.

**Baseline verification.** Root ran `cargo +nightly public-api -s --omit auto-derived-impls -p cranelisp-types` into a temporary file and confirmed byte-for-byte equality with the checked-in baseline using `cmp`. The generated diff contains exactly the three approved additions.

**Empty-publication lead (`dev`(src) §7 item 3): a confirmed source-read
lead, class `artifact-underkey`, mechanism a hypothesis.**

- Recording happens only at a staged publication. Two paths skip it:
  `worker.rs::check_cluster_to_staging` returns `None` when the expanded
  cluster has no checkable entry, and `prepare_cluster_commit_with_demands`
  then returns `Ok(None)`. So a cluster whose qualified macro head expands to
  nothing publishable records the head's module nowhere.
- review(src) A2 confirms this by source reading. It conforms to int.md
  §7.6.2's *record at publication*, but falls short of the approved fact in
  `interfaces.md`, which covers every macro head. It falsifies no allocated
  LD condition. The *macro heads recorded* grade holds only for attempts that
  publish.
- Reaching it needs a module whose whole checked cluster is empty after
  expansion. Whether such a module writes a cache entry at all is
  unobserved.
- Plausible wrong outcome: `a.cl` holds only `(b/m)`, and `m` expands to
  `(begin)`. `main` loads `a` without naming a member, for example through a
  glob import. After a cached run, `m` changes to expand to `(defn g [] 99)`
  and `main` starts calling `a/g`. The cached run then rejects or misbehaves
  where `--no-cache` exits 99.
- **Allocation LD-9 (`test`, e2e `--run`, stdlib-free, RED-first,
  `tests/cache.rs`, QR helper).** It runs in the
  [post-checkpoint `test` visit](#post-checkpoint-qa-batch--db-1-r1-v-ld-9-and-citation-pass-h1h4-2026-09-26)
  with DB-1 and R1-V.
  - Subject: the scenario above, cold then edited, compared with the
    cache-preserving `--no-cache` control. `main` loads `a` through a glob
    import (§8.3.2); a null import (§8.3.7) does not load it.
  - `(begin)` stands for any legitimate expansion that leaves the cluster no
    checkable entry. If no such expansion is accepted, `test` reports the
    subject unconstructable and the lead closes as unreachable.
  - Sibling: `a` also defines `(defn anchor [] 1)`. The cluster then
    publishes and records `b`, so the sibling is GREEN.
  - If the subject's cold run writes no cache entry for `a`, or it passes,
    `test` reports that. The lead then closes as unreachable and the design
    grade stands.
  - If RED, add
    `class=artifact-underkey locus=src/worker.rs::prepare_cluster_commit_with_demands found=S122 owner=/dev`. <!-- doc-check: literal reason="Defect-notation locus token; records where the defect lived" -->
    The locus is provisional, and `design`(int) settles the recording point.
- It is not an accepted residual. It does not gate the adequacy above,
  because it is outside the allocated conditions.

### Source-read lookup leads — classification (2026-09-26)

Source: [typecheck design §11](../../design/typecheck/typecheck.md#11-open-design-items)
and its §3.4 census. All five leads are **confirmed conformance defects**.
Each subject is RED for the predicted mechanism and its control GREEN
(`.local/s122-lookup-leads-test.log`, `tests/spec_08_modules.rs`). None is an <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
accepted residual. `design`(typecheck) is settling the correction.

**Effect on the lookup-dependency claim.** Neither route obstructs it, and no
LD condition changes.

- *Stacked bound.* The bound resolver of `program/register.rs` at this
  checkpoint (since replaced by `checker.rs::resolve_bound`) builds
  `FQTraitName(m, Tr)` from the spelled qualifier. Nothing in the defining
  module's check reads `m`'s table for it, and spec §7.12.1 rules out
  supertraits. The artifact is therefore a function of its own source, and a
  cache entry cannot go stale through this bound. The approved fact records
  only tables that answered, so it holds as written.
- *Pattern constructor.* The design's caller-side record names the module
  whose table answered for every accepted program. A rejected program writes
  no entry.
- The pattern cell in `dev`(typecheck)'s census holds for both the current
  route and a route converged onto the seam.
- Falsifier: a module-hash change to `m` makes a cached run differ from an
  uncached one, where `m` is reached only through a stacked bound or a
  qualified pattern.

**Requirement decision.** None. Spec §8.6.6 steps 1, 3 and 5, §8.6.1,
§8.5.4 edges 1, 3 and 9, §8.7.3 and §8.6.5 ("constructors use the same rule
in value and pattern positions") decide every cell. Accepting the
stacked-bound residual would retain a spec violation. Each is a Phase 5
defect under [METHOD §2.4](../../sprints/METHOD.md#24-deferral).

**Repro cells (`test`, e2e, stdlib-free).** Each subject differs from its
control only in the claimed cause. The `// defect:` lines carry
`class=resolver-mirror found=S122 owner=/dev` and the locus shown.

| ID | Subject; spec | Control | Observed before the fix | Locus; face |
|---|---|---|---|---|
| LB-1 | REPL, `PrimitivesOnly`: alias `(zz z)`, a trait `Tr` in `zz` and a local trait `Ts`, `(defn f [:Ts :z/Tr x] 7)`. The published scheme must constrain `a` by `Tr` in `zz` and by the local `Ts`; §8.6.6 step 1, §3.4.1 | Stack length 1, `[:z/Tr x]` | RED: displays `[:user/Ts :z/Tr a]`, an identity built from the alias. Control GREEN: `[:zz/Tr a]` | the bound resolver of `program/register.rs` at this checkpoint; wrong constraint identity |
| LB-2 | `--run`: `[:Ts :nosuch/Tr x]`, with no file backing `nosuch`, must be a reference-site error; §8.5.4 edge 3, §8.6.6 step 5 | `[:nosuch/Tr x]` | RED: accepted, exits 7. Control GREEN: rejected, naming `nosuch` | same; `wrong-accept` |
| LP-1 | `--run`: alias `(shapes s)`, `(match c [(s/Circle r) r])` must match as `shapes/Circle`; §8.6.6 step 1 | The same program with the pattern spelled `shapes/Circle`; the value `(s/Circle 8)` is common to both | RED: "unknown constructor in pattern: s/Circle". Control GREEN: exits 8 | `checker.rs::resolve_constructor_entry`; `wrong-reject` |
| LP-2 | `--run`: `shapes` declares `(deftype- Secret (Hid [:Int v]))` and a public `mk`; `(match (shapes/mk) [(shapes/Hid v) v])` from `main` must be a compile-time error; §8.7.3 | The value twin `(shapes/Hid 8)` from `main` | RED: accepted, exits 8. Control GREEN: "module 'shapes' has no member 'Hid'" | same; `wrong-accept` |
| LP-3 | `--run`: the pattern in an uncalled `(defn radius [c] (match c [(shapes/Circle r) r]))` is the program's only reference to `shapes`; `main` is `(Pure 8)`; §8.5.4 edge 1 (pattern position) | `radius`'s parameter annotated `:shapes/Circle`, which loads through the type gap | RED: "unknown constructor in pattern: shapes/Circle". Control GREEN: exits 8 | same; `wrong-reject` |

- **LB-1 observes the published scheme, not a call.** A `--run` call cannot
  discriminate: a declared bound that the body does not use is not checked at
  the call site in any spelling (DB-1 below). The REPL scheme is the scheme
  every caller instantiates, so it carries the identity condition in every
  mode. Limit: call-site acceptance through the bound is unobserved until DB-1
  is repaired. No `--run` twin is allocated then, because the call-site check
  reads this scheme.
- **LB-1 oracle repair (`test`, before `dev`(typecheck) runs the fix).** The
  subject asserts `[:user/Ts :zz/Tr a]` exactly. §3.4.1 and
  [REPL display §1.4](../../repl/spec/01-display-format.md#14-type-display) fix neither the
  constraint order nor any other rule that order would follow. The assertion
  must accept both constraints in either order, on `f`'s scheme line, and
  must reject the alias spelling `:z/Tr`. The cell's comment states the
  unchecked bound as current behaviour. It should name DB-1 as an open
  defect instead, so that the comment does not outlive the repair.
- **LP-3 makes the pattern the only reference, not the first in form order.**
  Any later value reference in the same file, such as
  `(radius (shapes/Circle 8))` in `main`, loads `shapes` before `radius`'s
  pattern is checked. The cell as first allocated was GREEN on both legs for
  that reason.
- Each cell discriminates a distinct partial fix:
  - alias substitution added to the rooted route (LP-1 green, LP-2 red);
  - convergence without a gap (LP-3 red);
  - resolving the bound without alias substitution (LB-1 red), and resolving
    it without rejecting an unbacked module (LB-2 red).
- Child-relative and prelude-fallback spellings of the pattern route are not
  allocated. They share the one bypass, and a repair converged onto the seam
  covers them. Falsifier: after the repair, a `(mod q)`-declared child's `q/C`
  pattern resolves to an absolute `q`, or `m/C` resolves where `m` only
  imports `C`. An undeclared registered child is R-1's subject below.
- No `--link` or REPL parity legs are allocated for LB-2 or LP-1 to LP-3.
  Every mode reaches the same typecheck routes.

**Why coverage missed them.**

- `tests/spec_06_pattern_matching.rs::fq_ctor_pattern_position_autoloads`
  claims pattern-position auto-load. In it, the parameter annotation and the
  value reference load `shapes` before the pattern is checked. The pattern is
  never the only reference, so it cannot discriminate. LP-3 is the missing
  condition.
- The other qualified-pattern cells use only `user/`, where the rooted and
  qualified routes coincide.
- The FT and FA cells covered the two type-or-trait routes only. The
  trait-only positions were already a recorded open lead.
- No broader variant matrix is allocated.

**Correction and completion.**

- `design`(typecheck) settles the routes: the bound resolves through
  `resolve_trait`, and the pattern route converges onto the qualified seam,
  including the gap for an unloaded module. The quasiquote `macros/SCons`
  lowering stays GREEN.
- `dev`(typecheck) repairs with a module cell for each face, and adds the
  census cell `[:Eq :b/Tr x]` giving `{b}`.
- Converging the pattern route retires the caller-side record. `sprint`
  decides whether that repair precedes the record's implementation.
- Done when the five cells pass, the LB-1 oracle repair has landed first, and
  `test` has marked each `// defect:` line fixed with past-tense framing.
- State, 2026-09-26: the first two conditions are met; see the lookup
  adequacy above. The fix is committed at `56e4d2e1`; the `fixed=` marking is
  owed as item T5 of the post-checkpoint `test` visit. None of the
  five comments frames its own defect as open; LB-1's names DB-1, which is
  open. `qa` has therefore restored the
  §8.5.4 edge 1 pattern-position band with LP-3, and cited LB-2's refusal
  there. It also cited LB-1 and LP-1 at §8.6.6 step 1, LB-2 at step 5 and
  LP-2 at §8.7.3. These bands land in the same change-set as the fix.

#### Producer review R-1 and A-4 — classification (2026-09-26)

Source: `review`(typecheck) of the lookup-dependency producer. Neither
finding was introduced by that change-set, and neither gates LD, the cache
correction or LB/LP. Neither is an accepted residual.

**R-1: undeclared registered child — a confirmed source-read lead, class
`resolver-mirror`, mechanism a hypothesis.**

- Value position reads a qualified spelling twice:
  - the types resolver first, which applies alias substitution and then the
    absolute path, with no child reading;
  - then the typecheck walk, whose `qualified_candidate_modules` synthesises
    `<current>.<q>` before the absolute path. `resolve_ref_target` records
    through the walk; the pattern route reads only the walk.
- `(mod q)` registers the alias `q → <current>.q`
  (at this checkpoint, through the submodule-alias writer of
  `src/process_form/dependency.rs`, which S130 removed; the cache-restore
  mirror was in `src/imports.rs`). A declared child therefore
  wins in both positions through the first reading, and the absolute module
  is never consulted.
- The two readings can diverge only for a registered `<current>.q` that the
  current module did not declare. The unit census world seeds exactly that
  shape. Reaching it in the product has not been observed.
- Spec reading: §8.11.2 item 1 defines the current module's submodule as one
  "registered via `(mod name)` in the current module". §8.5.4 item 2 confines
  child-of-current resolution to such submodules and to aliases, and
  §8.11.2.1 forbids a bare module name reaching the submodule in one
  position and the root module in another. For an undeclared `a.q`, §8.6.6
  step 3 does not apply, and the walk's synthesised candidate is the
  non-conforming reading. Its answer also depends on whether an unrelated
  module registered `a.q`, which is the face behind review's §3.4
  unrecorded-miss scenario.
- Refuter: `spec` reads §8.1.1's "a submodule of `foo`" into §8.6.6 step 3.
  The value leg below then expects the child; the pattern leg is unaffected.

**Allocation R1-V (`test`, e2e `--run`, stdlib-free, RED-first,
`tests/spec_08_modules.rs`), in the
[post-checkpoint `test` visit](#post-checkpoint-qa-batch--db-1-r1-v-ld-9-and-citation-pass-h1h4-2026-09-26),
with DB-1.**

- Construction: `a.cl` imports `[b [anchor]]`. `b.cl` imports from `a.q` and
  from the root `q`, so both are registered before `a` is checked. `a/q.cl`
  and `q.cl` each declare `(deftype T (C [:Int v]))` and `g`, returning 11
  and 99 respectively. `a` declares no `(mod q)`.

| Leg | `a`'s subject | Required | Predicted before the fix |
|---|---|---|---|
| Pattern | `(match (q/C 9) [(q/C v) v])` | Exits 9 under either reading (§8.6.5) | RED: a type mismatch between `q/T` and `a.q/T` |
| Value | `(q/g)` | Exits 99 (§8.11.2 item 1) | RED at 11 if the call follows the walk-recorded target; 99 means the divergence stops at the recorded identity, which `test` reports |
| Control | Both subjects, with `(mod q)` added to `a` | Exits 9 and 11 | GREEN |

- The control differs only in declaring the child.
- If the undeclared `a.q` cannot be registered before `a` is checked, `test`
  stops and reports that. R-1 is then product-unreachable, and the walk's
  synthesised candidate is a latent mirror that `design`(typecheck) settles.
- After the RED is observed, add
  `class=resolver-mirror locus=crates/cranelisp-typecheck/src/checker.rs::qualified_candidate_modules found=S122 owner=/dev`. <!-- doc-check: literal reason="Defect-notation locus token; the R1-V repair removes the synthesised candidate" -->
  The locus is provisional until `design`(typecheck) settles the route.
- The fix's module cell (`dev`(typecheck)) is P4's value twin in the census
  world. It asserts that value and pattern agree, and that the scheme and
  the recorded target name one declaration.
- No REPL or `--link` legs: every mode reaches the same typecheck routes.

**A-4: quasiquote `macros/…` capture — a candidate lead, not a defect of this
change.**

- Compiler-lowered quasiquote spellings (`macros/SCons`) resolve through the
  qualified seam in value position, and now in pattern position too, so a
  module alias or `(mod macros)` spelled `macros` redirects them.
- §9 promises that qualified `macros/…` access is available without an import.
  It does not say whether a user alias may shadow the compiler's own
  lowering; that is a hygiene question, and nothing observes it.
- No cell is allocated. Falsifier: a module that declares `(mod macros)` or
  imports an alias `macros`, and uses a quasiquote template or pattern,
  is rejected or matches the user's constructor.

#### Declared bound not checked at the call site — intake (2026-09-26)

**Observation.** `test` observed this in diagnostic cells while shaping
LB-1. Those cells have since been removed; no committed cell reproduces it
yet.

- `(deftrait Ts (ts [self] Int))`, `(impl Ts Int …)`, `(deftype U [:Int n])`,
  `(defn f [:Ts x] 7)` and `(defn main [] (Pure (f (U 1))))`: accepted,
  exits 7. `U` has no `Ts` impl.
- The same with body `(ts x)`: rejected with "no impl of trait main/Ts for
  type main/U".
- Qualification makes no difference: `[:z/Tr x]`, `[:zz/Tr x]`,
  `[:Ts :z/Tr x]` and `[:Ts :zz/Tr x]` with body `7` are all accepted at a
  type that lacks the `Tr` impl.

**Classification: a confirmed lead, face `wrong-accept`. The spec decides it,
and it is not a requirement ambiguity.**

- §3.9.2: a trait annotation restricts the parameter "to types that
  implement the named trait".
- §3.3.2: a constraint is "a claim the compiler checks", and "the caller
  relies on the constraint".
- §3.4 and §3.6.2: the constraint is part of the scheme, and instantiation
  copies it to the fresh variables. The REPL already publishes it: LB-1's
  scheme shows the unused `:user/Ts`.
- Two passages might appear to permit acceptance. Neither does:
  - §3.3.2 MUST (b)'s "a caller instantiating the variable at a concrete type
    MUST NOT be an error" is scoped to skolem escape ("The escape MUST arise
    only from the body").
  - §7.8.2's "identical results" compares an asserted constraint with the
    same constraint inferred. It does not exempt a constraint the body leaves
    unused.
- It is not a qualification defect. It belongs to neither the LB/LP routes
  nor the cache work, and it changes no LD condition.
  - A repaired check reads the trait home's impls at the call site. That is
    the instance-mediated limit already held for `spec` above, and it is not
    a new lookup-dependency case.

**Mechanism: settled by `design`(typecheck) from source, consistent with all
four recorded legs; observed at its seam only when `dev`'s cross-cluster
control runs** ([typecheck §9.2.1](../../design/typecheck/typecheck.md#921-declared-bounds-are-discharged-at-settlement)).

- DB-1 is cluster-local. A same-cluster caller pins the declared-bound
  variable through the shared substitution, generalisation then drops the
  bound, and no instance is minted, so nothing checks it.
- The control's rejection is located in `f`'s body at `(ts x)`, not at a
  call-site verification, so it discriminates this mechanism from the
  instantiation hypothesis this intake first recorded.
- A caller in another cluster reaches the mint's verification, which holds
  for nominal types and skips a function-typed argument. That skip is a
  second face of the same requirement on the other route.
- Refuter: the cross-cluster nominal control is accepted before the fix. The
  defect is then not cluster-local, and `design` revisits the route.

**Allocation DB-1 (`test`, e2e `--run`, stdlib-free, RED-first,
`tests/spec_03_types.rs`).** One cell, six legs. X1 and X2 cover the
cross-cluster route:

| Leg | Program | Required | Before the fix |
|---|---|---|---|
| Subject | `(defn f [:Ts x] 7)`, called as `(f (U 1))` | Rejected, naming `Ts` and `U` | RED: accepted, exits 7 (observed) |
| Control | The body is `(ts x)`; the call is the same | Rejected, naming `Ts` and `U` | GREEN (observed) |
| Stacked | `(defn f [:Ts :z/Tr x] 7)`, alias `(zz z)`, `U` implements `Ts` but not `zz/Tr`, called as `(f (U 1))` | Rejected, naming `Tr` and `U` | RED: accepted, exits 7 (observed) |
| Positive | `(defn f [:Ts :z/Tr x] 7)` with both traits implemented for `Int`, called as `(f 3)` | Exits 7 | GREEN (observed) |
| X1 | `Ts`, its `Int` impl and `(defn f [:Ts x] 7)` live in `zz.cl`; `main` defines `U` without a `Ts` impl and calls `(z/f (U 1))` | Rejected, naming `Ts` and `U` | Predicted GREEN, through the mint |
| X2 | As X1, called with a function value, such as `(z/f g)` for a `defn g` in `main` | Rejected, naming `Ts` | Predicted RED: accepted, exits 7. Not observable at e2e before the fix; see the batch intake |

- The control differs from the subject only in whether the body uses the
  constraint.
- The stacked leg discriminates a partial repair that discharges only the
  first constraint of a chain (§3.9.2: the chain is a conjunction), or only a
  trait homed in the calling module. `test` chooses a legitimate home for
  `zz/Tr`'s `Int` impl; if none is constructible without an orphan
  violation, it reports that instead of dropping the leg.
- The positive leg guards against an over-fix that rejects the definition or
  every call.
- If the subject is GREEN at `56e4d2e1`, `test` reports it and commits the
  cell as a regression guard without a `// defect:` line. `qa` then checks
  whether that checkpoint's typecheck changes discharged the constraint
  before closing the lead.
- The `// defect:` line's locus becomes
  `crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner`,
  where `design`(typecheck) places the missing settlement check. `test`
  changes it before the fix is committed.
- If the control or the positive leg fails, `test` stops and reports it as a
  separate intake.
- X1 is the discriminating control for the cluster-local mechanism, and it
  fences the `verify_constraints` convergence. X2 is the function-head face:
  the impl-target grammar ([spec §7.3](../../spec/07-traits.md#73-trait-implementation))
  admits no function type, so no function type implements a trait and
  §3.9.2 requires rejection.
- No REPL or `--link` legs. Every mode reaches the same judgment within one
  cluster, and X1 and X2 cover the other route.

**Disposition.**

- `sprint` schedules DB-1 in the
  [post-checkpoint `test` visit](#post-checkpoint-qa-batch--db-1-r1-v-ld-9-and-citation-pass-h1h4-2026-09-26).
  The LB-1 oracle repair it once accompanied landed in `56e4d2e1`.
- When DB-1 is repaired, LB-1's comment in `tests/spec_08_modules.rs`, which
  names DB-1 as open, moves to the past tense in the same change-set.
- It does not gate the lookup-dependency work, the cache correction or LB/LP.
- Once DB-1 is RED, the lead is a Phase 5 defect under
  [METHOD §2.4](../../sprints/METHOD.md#24-deferral).
  - `design`(typecheck) settles where the declared constraint is discharged.
    `sprint` chooses whether that shares the current route design.
  - `dev`(typecheck) repairs with a module cell.
  - The full suite at that fix is the regression check for any program,
    fixture or example that calls through an unused declared constraint.
- The §3.9 and §3.9.2 bands now carry `[S122 …]` for the call-site
  restriction. `qa` restores them from DB-1's cells once the repair passes.
- This subsection is the open record until DB-1 is committed. After that, the
  failing cell is the record.

## Post-checkpoint QA batch — DB-1, R1-V, LD-9 and citation-pass H1–H4 (2026-09-26)

**Basis.** Checkpoint `56e4d2e1`: 6144 passed and 1 skipped
(`.local/s122-lookup-int-dev-full.log`), with independent reviews clear and the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
generated types API delta user-confirmed. This batch reopens none of that
evidence. The limits recorded under
[lookup adequacy](#adequacy-2026-09-26) stand unchanged. H1–H4 come from the
`test` citation pass (`.local/s122-citation-cleanup-test-result.md`), which <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
changed comments only.

**The three leads.** No cell exists for any of them at `56e4d2e1`, and no new
evidence bears on them. Each stays open; none is an accepted residual.

| Lead | Allocation | Change in this batch |
|---|---|---|
| DB-1 | [Declared bound not checked at the call site](#declared-bound-not-checked-at-the-call-site--intake-2026-09-26) | Adds the stacked, alias-qualified leg and the GREEN-at-checkpoint stop rule |
| R1-V | [Producer review R-1](#producer-review-r-1-and-a-4--classification-2026-09-26) | None. The value leg's expected 99 rests on §8.11.2 item 1, which defines a registered submodule as one declared by `(mod name)` in the current module, and on §8.11.2.1's uniformity rule. The recorded refuter stands |
| LD-9 | [Empty-publication lead](#adequacy-2026-09-26) | Names the glob import and the unconstructable-subject stop rule |

**H1 — backend DTO presence rows (`tests/facade_pif_rows.rs`).**

- `rows_03_04_linker_and_object_artefact_named_in_backend_pub_api` is a
  maintenance check stricter than its authority.
  - No standing design requires `ObjectArtefact`, and nothing produces it.
  - [Compile-to-module §10](../../design/backend/compile-to-module.md#10-cache-hit-loading)
    leaves keeping or removing `load_object` and `LinkerArtefact` to `arch`
    and the user.
  - `tests/public_api_relocations.rs` already fails on any divergence between
    the live surface and the committed baseline, and the user gate governs
    every regeneration. So the row's only unique failure is a false refusal
    after an approved removal.
  - **Retire the test.** No product or API change follows. The open
    `load_object` decision stays with `arch` and the user, untriggered by QA.
- `row_05_linker_error_enum_named_in_backend_pub_api` stays as a maintenance
  check.
  - `LinkerError` is the typed result of the public `Linker::get_symbol`,
    which `src/result_owner.rs` consumes across the crate boundary. Its
    placement follows Principle 15.
  - The test's comment claims that no standing design requires the type.
    That claim is false, so `test` rewords it to cite `Linker::get_symbol`'s
    typed result (`crates/cranelisp-backend/src/error.rs` rustdoc).

**H2 — `platform_repr_c_field_order_frozen`.**

- Authority: [platform §4.3](../../design/platform/platform.md#43-version-discipline).
  The JIT and DLLs read these structs by hard-coded byte offsets.
  `PlatformManifest` is DLL-constructed and `HostCallbacks` is DLL-read, so
  both are ABI-governed.
- Plausible wrong outcome: two fields of either type are reordered without an
  `ABI_VERSION` bump. In-workspace platforms rebuild against the same source
  and still pass. An out-of-tree DLL built at the same version then misreads
  the boundary, which is memory-unsafe.
- Nothing catches that today. The baseline emits fields alphabetically, and
  only `PlatformFn` has an offset pin
  (`crates/cranelisp-platform/src/tests.rs::platform_fn_repr_c_field_order_v8`). <!-- doc-check: literal reason="Test name at S122; it carries the ABI version and is renamed at each bump" -->
  Platform §7's claim that the layout pins make a field-order change
  conspicuous is false for these two types.
- **Allocation P-1 (`dev`(platform), module, safety fence).**
  - Mirror the `PlatformFn` pin for `PlatformManifest` and `HostCallbacks`:
    offsets strictly increasing in declaration order, the leading field at 0,
    and the type naming the `ABI_VERSION` it freezes.
  - A compile-time assertion is an acceptable alternative, at `dev`'s choice.
  - Detection proof in the same change-set: swap two fields, observe the pin
    fail, then revert.
  - Platform §7's claim then holds as written, and no design edit is needed.
- The e2e test remains a maintenance check of the `#[repr(C)]` attribute and
  the field set. `test` changes its two "ORDER" assertion messages to "SET",
  and names P-1's pins once they exist.

**H3 — `platform_send_sync_claims_match_invariants`.**

- **Current scope: retire the four negative legs.**
  - They cover `!Send`/`!Sync` on `OwnedPlatformFnDescriptor` and
    `PlatformManifest`, and no design or spec requires those properties.
  - An auto-derived `Send` is checked by the compiler and is sound by
    construction. An explicit `unsafe impl` is visible in the baseline and
    passes the user gate.
- The positive `PlatformFn` legs stay. They are a safety fence for platform
  §7's `unsafe impl Send + Sync`, justified by invariant 6.
- **Future scope ([ACT-0955](../../sprints/actions/ACT-0955-omit-auto-traits-from-public-api-baselines.md), Q13), not this batch.**
  - ACT-0955 states that explicit impls remain visible under
    `--omit auto-trait-impls`.
  - Its owner confirms the two `PlatformFn` rows survive the regeneration.
    If they do not, the owner adds a direct compile-time `Send + Sync`
    witness.
  - The negative legs are already gone, so ACT-0955 need not carry them.

**H4 — `process_form_dispatch_function_gap_does_not_speculatively_jit`.**

- The fixture `(begin (defn f [] (g 1)) (defn g [x] x))` produces no gap. `g`
  is defined in the same cluster, and the
  [§6.2 codegen batch](../../design/int/int.md#62-cluster-orchestration)
  legitimately JIT-compiles it.
- The needles `JitWrite g` and `JitWrite user/g` cannot match the trace
  format `JitWrite\tmodule=… symbol=g` (`src/got_trace.rs`). So the negative
  leg cannot fail, and its premise is wrong.
- Its remaining leg only proves the trace exists. That duplicates
  `tests/got_trace.rs::got_trace_emits_jit_write_event`.
- [Int §6.3](../../design/int/int.md#63-gap-production)'s "nothing is
  speculatively JIT-compiled" is supported by source ordering, not measured.
  In `src/worker.rs::prepare_cluster_commit_with_demands`, both gap returns
  precede codegen planning, and failure publishes nothing (Q2, LD-I I8).
- The residual has low impact: duplicated work, not published state. No
  e2e replacement is allocated.
- **Retire the test.** The claim's grade is *asserted with a named
  falsifier*: a GOT trace that shows a `JitWrite` for a definition of a
  cluster whose check returned a gap, before that cluster's successful retry.

**Traceability bands (`qa`, applied).**

- [Spec §3.9.2](../../spec/03-types.md#392-trait-constraint-annotations)
  cites LB-1 for the published conjunction.
- §3.9.2 and the §3.9 heading carry `[S122 …]` for the unevidenced
  call-site restriction.
- No other band changes. R1-V and LD-9 touch no annotated row.

### Handoff

**`test` — one visit.** Items T1–T3 are RED-first and follow their
allocations. T4 and T5 change no behaviour.

- **T1** DB-1 (four legs).
- **T2** R1-V.
- **T3** LD-9.
- **T4** Test retirements and repairs:
  - retire `rows_03_04_linker_and_object_artefact_named_in_backend_pub_api` (H1);
  - reword `row_05`'s comment (H1);
  - change the two "ORDER" assertion messages to "SET" (H2);
  - remove H3's four negative legs and their comment claim;
  - retire `process_form_dispatch_function_gap_does_not_speculatively_jit` (H4).
- **T5** Add `fixed=S122/56e4d2e1` to the 14 `// defect:` lines, and move
  any present-tense framing to the past tense.
  - `tests/cache.rs`, nine lines:
    - `cache_qualified_reexport_first_hop_change_matches_uncached_run`;
    - `cache_qualified_constructor_tag_change_matches_uncached_run`;
    - `cache_qualified_accessor_field_order_change_matches_uncached_run`;
    - `cache_qualified_type_only_field_change_matches_uncached_allocator_counts`.
      Its "does not yet load `b`" also goes to the past tense.
    - `cache_qualified_macro_head_expansion_change_matches_uncached_run`;
    - `cache_qualified_reexport_chain_inner_hop_change_matches_uncached_run`;
    - `cache_repl_rewrite_of_restored_module_then_lookup_change_matches_uncached_run`;
    - `cache_repl_expression_turn_in_restored_module_keeps_warm_hit_and_matches_uncached_run`;
    - `cache_qualified_reference_in_macro_clause_body_change_matches_uncached_run`.
  - `tests/spec_08_modules.rs`, the five LB/LP cells.
- Completion:
  - each RED is observed for the predicted reason with its control GREEN;
  - each stop rule is reported rather than worked around;
  - `spec_link_check.py` and `spec_coverage_reconcile.py` report no new
    finding;
  - the focused run lists exactly the intended REDs.

**`dev`(platform).** P-1 (H2), with its detection proof and the `dev`
release gate.

**Mechanical record updates.** No decision is needed; each owner verifies
against source first.

- **`arch`:** the `design/arch/interfaces.md` §"Qualified lookup
  dependencies" status becomes "committed at `56e4d2e1`".
- **`design`(typecheck):** the `typecheck.md` status lines at §3.4, §3.5 and
  §7.3.1 still read "uncommitted".
- **`design`(int):**
  - the `int.md` §7.6.2 status and the §16.0 lookup items still read
    "uncommitted"; the empty-publication lead is classified as LD-9;
  - add H4's falsifier beside §6.3's speculative-JIT sentence.

**Routing after the REDs.** Each confirmed RED is a Phase 5 defect under
[METHOD §2.4](../../sprints/METHOD.md#24-deferral):

- DB-1 goes to `design`(typecheck), then `dev`(typecheck);
- R1-V goes to `design`(typecheck), which settles the synthesised candidate,
  then `dev`(typecheck);
- LD-9 goes to `design`(int), which settles the recording point, then
  `dev`(src).

**Authority decisions.** None is needed now.

- The spec decides DB-1.
- R1-V's value reading has a recorded refuter. If `spec` or the user adopts
  it, only the value leg's expected exit changes.
- No public-API change is proposed.
- The open `load_object` decision is not triggered.

**Observed, not allocated.** Several S122 repros that pass at `56e4d2e1`
lack a complete `fixed=` token:

- `tests/cache.rs`:
  - the `cache_validity_check` cells;
  - `fq_type_only_reference_loads_its_module_on_a_fresh_compile`;
  - two lines stamped `fixed=S122` without a SHA;
- `tests/spec_08_modules.rs` lines 757, 788, 878 and 920.

The notation then misreports them as open. `sprint` may fold them into T5 if
`test` derives each fixing commit from Git. `test` must not guess a SHA.

## Batch intake — completed evidence, DB-1 refinement and new leads (2026-09-26)

**Basis.** The reports are `.local/s122-post-checkpoint-test-result.md`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-platform-dev-result.md` and its review, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-int-dev-result.md` and its review, and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-typecheck-design-result.md`, with the logs they cite. The <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
DB-1 and R1-V implementation is in progress and is not judged here.

### Completed evidence

| Item | Verdict | Remaining |
|---|---|---|
| T1–T3 | Adequate pre-fix records. DB-1, R1-V and LD-9 each failed for the predicted reason, with every control GREEN. No stop rule fired | None |
| T4 (H1–H4) | Applied as allocated. The reconciler reports no dead citation | `test`: `platform_repr_c_field_order_frozen`'s comment names the two v11 pins beside `_v8` (comment only) |
| T5 | Exactly 14 stamps, with present-tense framing removed | The unallocated `fixed=` tokens listed above remain `sprint`'s choice |
| P-1 | **Closed, adequate.** A safety fence, *measured*: the planted swap failed both new pins through their intended assertions, the `_v8` control stayed GREEN, the restore is byte-verified and the final run is 88 of 88 | None. Residual map: a reorder is caught by the pins; an added, removed or renamed field, or a changed field type or width, is caught by `tests/public_api_relocations.rs` under the user gate; a dropped `#[repr(C)]` is caught by the e2e maintenance check. The out-of-tree DLL scenario remains unobserved by construction |
| LD-9 | **Adequate for its condition; closure waits on R-1.** The two positive unit rows and the e2e cell were RED before the decision change and GREEN after it; both negative rows stayed GREEN. The 30-iteration control shows the REPL failures below are independent of this change | R-1, then a finding-scoped re-review, then `design`(int) confirms the §7.6.2.1 grade sentence and status lines. The `fixed=` stamp follows the commit |

- **R-1.** An exhaustive destructure in `OwedFacts::is_empty` makes the
  completeness claim true through Rust's own rule that a struct pattern
  without `..` must name every field. No planted-field run is required. The
  re-review confirms that the pattern has no rest pattern. A-1 (the rename) is
  optional.
- **LD-9 REPL turn.** It stays *asserted* with the §7.6.2.1 falsifier, and no
  cell is allocated. Review verified that `finalize_cluster` is the one
  production caller, and every mode reaches it. A REPL cache cell would also
  inherit RR-1 until that is repaired.

### DB-1 — mechanism refinement consumed

- The [intake](#declared-bound-not-checked-at-the-call-site--intake-2026-09-26)
  now carries the settled mechanism, the settled locus and legs X1 and X2.
- **X1 and X2 timing and limit.** `test` adds them after `dev`(typecheck)
  releases the tree and before the commit. Neither can be run against the
  pre-fix source at e2e, because the fix is in progress and no isolated
  pre-fix build is available. Their pre-fix states are established at the
  same seam by `dev`'s cross-cluster control cell and function-type module
  cell (typecheck §9.2.1 *Evidence*). `dev` must log them GREEN and RED
  respectively before the fix.
- **`dev`(typecheck): two added positive module cells,** guarding the false
  rejections that the design names:
  - a multi-signature definition whose selected arm's declared bound is
    satisfied by a same-cluster caller is accepted;
  - a higher-kinded bound pinned in the same cluster at a constructor that
    implements it is accepted.

  Both cells are GREEN before and after the fix, and they join the negative
  leg of the detection proof. If `dev` cannot write the second through a
  legitimate program, it reports that instead. The first is delivered; the
  second stopped by that rule and is retired (see
  [closing judgment](#correction-basket--closing-qa-judgment-2026-09-26)).
- **Design citation (advisory, `design`(typecheck)).** §9.2.1 grounds "a
  function head implements nothing" in spec §3.3.3. The governing text is the
  impl-target grammar in spec §7.3, which admits no function type. Correct it
  when the section is next touched.
- **Bands.** Restored once all six legs passed; see the
  [closing judgment](#correction-basket--closing-qa-judgment-2026-09-26).

### R1-V

`design`(typecheck) §3.6 changes no allocation. The §8.11.2 heading cites
R1-V's GREEN cell and carries IR-1's RED positions; `qa` restores it fully
when IR-1 passes.

### New leads — classification

**RR-1: a REPL session over a restored module whose object binds a module
reached only through the callee walk.**

- **Observed.** Both builds show the same failures, and so do the earlier
  8-iteration pairs:

  | Build | Rewrite cell | Expression-turn cell |
  |---|---|---|
  | Fix (`.local/s122-batch-int-dev-fix-stress30.log`) | 10 of 30 | 2 of 30 | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  | Control (`.local/s122-batch-int-dev-control-stress30.log`) | 9 of 30 | 4 of 30 | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **Faces.**
  - (i) One expression-turn failure prints `module 'a' failed: codegen error
    at 0..0: unresolved symbol: __cranelisp_got_c` at `(import [a [g]])`.
    `a.o` binds `c`, which the session reaches only through the callee walk.
  - (ii) The other five expression-turn failures print nothing after the
    `a>` prompt: `(g)` shows no result, and the assertion does not report the
    exit status.
  - (iii) In the rewrite cell's sibling leg, the unchanged `--run` after the
    session misses `a`. The assertion does not print the session's output.
- **No stale service.** The cached-versus-uncached comparison
  (`tests/cache.rs:2504`) failed only in LD-9's cell in the control build. No
  leg that compares a cached run with an uncached one failed in either cell.
- **Mechanism: a hypothesis, not observed at its seam.**
  - `try_cache_hit_load` registers the restored module with the scheduler,
    making its object loadable, before phase 9 installs that module's
    imports, re-export targets and callee modules. A concurrent load of
    `a.o` can therefore bind `__cranelisp_got_c` before `c` is installed.
  - Circumstantial support: the rewrite sibling's `a` imports `r`, which the
    walk visits before the callee `c`. That sibling fails about three to five
    times as often as the expression-turn cell, whose `a` imports nothing.
  - The `--run` callee-only cell,
    `cache_fq_only_dependency_change_not_imported_by_entry_matches_uncached_run`,
    passed all 60 iterations.
  - Face (iii) may instead come from a quit-time persist that is not drained
    before the process exits.
  - Refuter: the failures persist at the same rate when the session installs
    `c` before `a`, or a failing run's trace shows `c` installed before `a.o`
    loads.
- **Classification: a confirmed defect symptom; the attribution is
  provisional.**
  - Face (i) is a spec-valid program failing in the REPL where `--run`
    succeeds, over unchanged sources that `repl/spec/14-file-watching.md`
    §14.7 serves from cache.
  - The provisional owner is `design`(int), then `dev`(src). The class is
    `shared-state-write-race`.
  - It is a Phase 5 defect under
    [METHOD §2.4](../../sprints/METHOD.md#24-deferral), and it is not an
    accepted residual.
- **Why coverage missed it.** F1 accepted the callee walk on `--run` evidence
  alone, and this plan held that every mode shares the restore walk. The walk
  is shared, but the concurrency around loading a restored object is not.
  Until LD-3 and LD-8, no REPL leg restored a module that reaches another
  only through a callee.
- **Grade implications.**
  - [int §7.6.2](../../design/int/int.md#762-lookup-dependencies) *retained
    earlier entry is sound* stays *measured*. Every iteration that reached the
    comparison agreed. A failure before the comparison observes nothing; it
    is not a counter-example.
  - [int §7.6.1](../../design/int/int.md#761-callee-module-edges)'s callee
    walk is *measured* for `--run` and falsified intermittently in the REPL.
  - A full `cargo nextest run --no-fail-fast` can fail on exactly three
    cells, and such a failure traces to RR-1: the committed RR-1 cell
    `cache_repl_import_of_restored_module_reaching_callee_only_module_evaluates`
    (reliably RED while RR-1 is open); the expression-turn cell at its
    session assertion; and the rewrite cell at its session or unchanged-run
    assertion (`tests/cache.rs:2630` and `:2638` in the current tree). A
    failure at any other site does not trace to RR-1. A single green run of
    the two older cells does not show that RR-1 is absent.
- **Allocation (`test`, then `design`(int) and `dev`(src)).**
  1. Repair the instrument. Both cells' failure messages report the REPL
     session's exit status, stdout and stderr. This is a maintenance check
     of the cell.
  2. Capture. Run the `cache` binary with `--stress-count 30` and add
     `CRANELISP_SCHEDULER_TRACE=1` to the session leg. For each failing
     iteration, record the exit status or signal and the order of `c`'s
     installation and `a.o`'s load.
  3. Control, under the same load: the session runs `(import [c [f]])`
     before `(import [a [g]])`, and is otherwise identical. It is predicted
     never to fail.
  4. Commit the smallest REPL cell that reproduces face (i) or (ii). Repeat
     the session within the cell if a single session rarely fails, and
     report the rate alone and under load. If it does not fail alone, commit
     it as a partial reduction that names what is unknown. The provisional
     `// defect:` line is
     `class=shared-state-write-race locus=src/process_form/cache_restore.rs::try_cache_hit_load found=S122 owner=/dev`. <!-- doc-check: literal reason="Defect-notation locus token" -->
  - **Stop rule.** If the control fails at a similar rate, the hypothesis is
    refuted. `test` reports that, writes no `// defect:` line, and `qa`
    re-attributes.
  - `design`(int) then settles when a restored module's object may load
    relative to its dependencies' installation, and the quit-time drain if
    the capture implicates it. `dev`(src) repairs it with a deterministic
    module row at that seam.

**IR-1: a bare import or export name reaches an undeclared child.**

- **Source at intake, verified.** The former relative resolver in
  `src/process_form/dependency.rs` returned `<current>.<name>` when any module
  had registered it or a file backed it. The delivered IR-1 correction used a
  declared-children reader in `src/imports.rs`, whose role
  `src/imports.rs::SpecResolver` holds since S130.
  [Spec §8.11.2](../../spec/08-modules.md#8112-module-resolution-search-order)
  tier 1 requires that the current module declared `(mod name)`.
- **Classification: a confirmed source-read lead; not executed.**
  - The spec decides it: §8.11.2 item 1, and §8.5.4 item 2's rule against
    inventing a child. It shares R1-V's recorded refuter.
  - After R1-V's repair, a module that imports `q` and names `q/g` resolves
    the two positions to different modules, which §8.11.2.1 forbids. Before
    the repair, both positions take the non-conforming child.
- **Allocation IR-1 (`test`, e2e `--run`, stdlib-free, RED-first,
  `tests/spec_08_modules.rs`, beside R1-V and reusing its files).** `a/q.cl`
  exists, and no other module imports `a.q`.

  | Leg | `a` | Required | Predicted |
  |---|---|---|---|
  | Import | `(import [q [g]])` and `(defn h [] (g))`, with no `(mod q)` | Exits 99 | RED: exits 11 |
  | Export | `(export [q [g]])`, and `main` calls `g` imported from `a` | Exits 99 | RED: exits 11 |
  | Controls | Each leg with `(mod q)` added | Exits 11 | GREEN |

  - The route is in `src/`, so the RED is predicted both before and after
    R1-V's repair.
  - If a subject exits 99, `test` reports it, and the lead closes for that
    position.
  - The provisional `// defect:` line is
    `class=resolver-mirror locus=src/process_form/dependency.rs::resolve_current_module_relative found=S122 owner=/dev`. <!-- doc-check: literal reason="Defect-notation locus token" -->
- **Route.** `design`(int) settles both stages — the import and export
  handlers and the late installer in `src/imports.rs` — because §8.11.2.1
  requires them to agree. `dev`(src) then repairs.
- It does not block R1-V. If IR-1 is deferred, the deferral must name the
  divergence that R1-V's repair exposes.

**BN-1: impl existence matches a type by its bare name.**

- **Source at intake, verified.** The former bare-name impl-existence helper
  in `crates/cranelisp-typecheck/src/checker.rs` compared `shell.impl_type.name`
  with a bare `TypeName`. Every satisfaction site inherited it. The delivered
  BN-1 correction replaces that helper with the canonical-identity probe
  `crates/cranelisp-typecheck/src/checker.rs::impl_shell`.
- **Classification: a confirmed source-read lead, face `wrong-accept`; not
  executed.** The spec decides it: a type's identity includes its module
  (§8.1), and an impl is for that type (§7.3).
- **Allocation BN-1 (`test`, e2e `--run`, stdlib-free, RED-first,
  `tests/spec_07_traits.rs`).**
  - `zz` declares `Tr`. Module `m` implements it for its own `U`. `main`
    loads `m`, defines its own `U` with a different field type and no `Tr`
    impl, and calls `tr` at `main`'s `U`.
  - Required: rejected, naming `Tr` and `main/U`.
  - Control: the same program with `main`'s type named `V`. It is predicted
    GREEN.
  - Predicted RED: accepted. `test` reports the face, whether an exit value,
    a crash or a codegen error.
  - The `// defect:` line is
    `class=wrong-accept locus=crates/cranelisp-typecheck/src/checker.rs::has_impl_in_home found=S122 owner=/dev`. <!-- doc-check: literal reason="Defect-notation locus token" -->
- **Route.** `design`(typecheck) settles the canonical identity through the
  shared step, then `dev`(typecheck). It becomes a Phase 5 defect once RED.

**PM-1: `PlatformManifest` is returned by value.**

- **Source.** Review cites the host's call signature in `src/platform.rs`
  and the struct in `crates/cranelisp-platform/src/lib.rs`.
- **Reasoning.** The host sizes the return slot from its own definition. A
  DLL built against a larger manifest therefore writes past that slot before
  the host reads `abi_version`.
  [Platform §4.3](../../design/platform/platform.md#43-version-discipline)
  states that a version mismatch fails the load. That holds for an older
  DLL, but not for a newer DLL whose manifest grew.
- **Classification: a design-claim defect established by ABI reasoning, and
  unmeasured.**
  - Only an out-of-tree DLL built for a later ABI and loaded by an earlier
    host reaches it; no in-workspace path does.
  - It is future, release-relevant work, not S122 acceptance evidence, and
    `qa` accepts no residual for it.
- **Route.** `design`(platform) with `arch`. Any correction changes the
  host–DLL boundary and passes the user gate. `qa` allocates evidence once a
  shape is chosen. `sprint` and the user decide whether it is filed or
  deferred.

### Maintenance and future items

- **Maintenance.**
  - The `clippy -D warnings` failures in `cranelisp-types` and the three
    warnings in `cranelisp-platform/src/lib.rs` are in files that P-1 left
    byte-identical to `56e4d2e1`. They are not P-1 gate failures, because
    that gate is "no new lint". They route to `dev`(types) and
    `dev`(platform).
  - `cargo fmt --check` reports drift in the files `test` listed, including
    committed `tests/spec_08_modules.rs`. It is not a gate; each owner
    formats the file when next touching it.
  - The `_v8` pin can converge onto P-1's helper when `dev`(platform) next
    touches the file (review advisory 3).
- **Future.** Per-publication overwriting of `unresolved_dispatch` in REPL
  sessions (int review A-3) is a `design`(int) lifecycle question. It has no
  observed failure, and `qa` allocates evidence when a condition is stated.

## Correction basket — closing QA judgment (2026-09-26)

**Basis.** `.local/s122-batch-typecheck-dev-result.md` and its review, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-typecheck-rq1-dev-result.md`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-followup-test-result.md`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-int-r1-review-result.md`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`.local/s122-batch-typecheck-rq-review-result.md`, and the logs they cite. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
This is correction-basket adequacy, not sprint acceptance. The
finding-scoped re-review resolved RQ-1 and RQ-2, accepted the HKT stop rule,
and left advisories AD-6 (below, allocated) and AD-7 (`test`).

### Corrections

| Item | Verdict | Remaining before closure |
|---|---|---|
| DB-1 | **Adequate for the single-signature routes and both clusters.** Module cells RED-first with the detection proof; the e2e cell passes all six legs, each as a type error. X1 and X2 have no pre-fix e2e observation; their pre-fix states rest on the module control (GREEN) and function-type cell (RED). The multi-signature positive cell is a verified negative-leg member | The clause-arm rejection cell below |
| R1-V | **Adequate.** RED-first 4 of 4 with the detection proof; e2e RED before the fix, GREEN with its control after | None for evidence. Review AD-1 (stale comments, `dev`) and AD-2 (`design`) are not evidence items |
| LD-9 | **Adequate; the evidence closes.** R-1 is structural: the exhaustive destructure fails with E0027 on a planted field, and the pre-fix body did not. The re-check found no new finding, and [int §7.6.2.1](../../design/int/int.md)'s grade carries the reviewed wording. The REPL-turn path stays *asserted* with its falsifier | The `fixed=` stamp after the commit (`sprint`) |
| P-1 | Closed and adequate, unchanged. The `_v11` pins are named in the e2e comment | None |
| RQ-2 fixture | **Attribution closed: a fixture defect**, entered when the D4 cell was written. It required acceptance of a same-cluster pin that §3.9.2 rejects, and DB-1 hid it. The repaired fixture has its contrast: without the impl, a type error naming `eqmod/Eq`; with it, exit 0. D4's old face would fail the cell either way. Limit: a D4 regression cannot be planted. Re-review resolved | AD-7 comment repair (`test`, not a gate) |

**Multi-signature clause-arm rejection (review AD-6) — allocated to
`dev`(typecheck), module.**

- Plausible wrong outcome: the settlement check stops visiting
  multi-signature clause registrations. Every present cell stays GREEN, and
  an unimplemented bound on a clause is accepted, which is DB-1's own
  `wrong-accept`.
- The positive clause cell cannot see it, because an accepted program never
  reaches the arm that builds the failure.
- Condition: `DECLARED_BOUND_WORLD` with clause 1's bound changed from `:Tr`
  to `:Ts`, as in the RQ-1 visit's temporary variant. It is rejected, naming
  `Ts`, `U`, the parameter, and the authored family `f`, not an internal
  clause name. The location lies within `f`'s definition; the cell does not
  require a particular clause span (§9.2.1 does not state one).
- Detection is already recorded: that program was accepted under the
  discard mutant and rejected on the real source
  (`.local/s122-batch-typecheck-rq1-dev-mutant.log`). No new mutant run is <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  required.

**HKT stop rule — accepted; the allocated cell is retired.** A declared
bound is written only from parameter-position annotations on a kind-`*`
variable. The only candidate, `(defn h [:Functor x] 7)` called as
`(h (Some 1))`, is outside the language: spec §7.8.3 excludes functions
polymorphic over all instances of an HKT trait, and §3.7 has kind-`* -> *`
constructors implement such traits. The current acceptance of that program
is a characterization, and no cell pins it. Its meaning is a normative
question below.

**Bands (applied).** [Spec §3.9.2](../../spec/03-types.md#392-trait-constraint-annotations)
is `[Tested+Neg]`, citing the DB-1 e2e cell beside LB-1, and the §3.9
heading's `[S122 …]` tag is removed.
[§8.11.2](../../spec/08-modules.md#8112-module-resolution-search-order)
cites R1-V's cell and keeps `[S122 …]` for IR-1's RED import and export
positions.

### Defects and questions for the user

None of these is an accepted residual. Each Phase 5 defect is fixed,
deferred with a rationale the user approves, or Phase 5 closes short
([METHOD §2.4](../../sprints/METHOD.md#24-deferral)).

| ID | Classification | Evidence | Route |
|---|---|---|---|
| RR-1 face (i) | **Phase 5 defect**, acceptance, `mode-divergence` face; class `shared-state-write-race`. **Attribution supported:** the `c`-first control never showed it (0 of 460 sessions), and in all 5 captured failures the scheduler trace orders `a` failed before `c` registered | Committed RED cell; about 24% of sessions alone, 32% under load | `design`(int), then `dev`(src) |
| RR-1 face (ii) | **Phase 5 defect, memory-safety face:** a REPL SIGSEGV at `(g)` over unchanged cached sources. **Mechanism unknown.** The control cuts it about tenfold (9 of 400 sessions) but does not remove it. Face (i) sessions also end in SIGSEGV at `(g)` after the failed import, so a call through an unpopulated slot is a hypothesis for both, not an observation | No trace survives the signal; the scheduler and GOT traces are flushed at drop | See the decision below |
| IR-1 | **Phase 5 defect**, `resolver-mirror`. Both subjects RED as predicted, both controls GREEN | Committed RED cell | `design`(int) for both resolution stages, then `dev`(src). A deferral must name the §8.11.2.1 divergence R1-V now exposes: `(import [q …])` reaches the undeclared child while `q/…` reaches the root |
| BN-1 | **Phase 5 defect**, `wrong-accept`. Typecheck accepts `tr` at `main/U` through `m`'s impl for `m/U`; the observed face is a loud codegen entry-miss (`m/Tr.tr$main/U`). No silent wrong dispatch is observed. The control (`V`) is rejected as a type error | Committed RED cell | `design`(typecheck), then `dev`(typecheck). §9.2.1's shared step inherits it |
| HKT annotation | **Normative loose end.** Whether a parameter annotation naming a higher-kinded trait is rejected as a kind mismatch. Today it is silently accepted, with unspecified meaning. It does not bear on DB-1 | Source read and one deleted probe | `spec` frames it; the user decides |
| PM-1 | Unchanged: future versus now is pending with the user | — | `sprint` and the user |

**RR-1 face (ii) decision (user, through `sprint`).** QA recommends
sequencing, not a new capability. Repair face (i) first. Then re-run the
same stress capture on the corrected build and on the current control, with
the same input, and state face (ii)'s residual rate as a number. Only if it
stays non-zero is an observation that survives the signal needed. The
options, not decided here, are core-dump capture (environment) or an
unbuffered trace mode (`dev`(src), a product diagnostic). Either is the
user's choice.

**Not allocated.**

- The rewrite cell's session assertion does not require the import to
  succeed, so face (i) appears there as face (iii). The committed RR-1 cell
  already carries face (i). Revisit only if the rewrite cell stays
  intermittent after RR-1 is repaired.
- X1's bare `U` rendering is an instance of review AD-4, already a
  `design`(typecheck) lead ([typecheck §11](../../design/typecheck/typecheck.md#11-open-design-items)).
- Review AD-7: the D4 fixture's header (`tests/spec_08_modules.rs`, above
  the cell) still describes D4 in the present tense, and its claim that a
  single `:Eq a` annotation is read only as a type is now false. This is
  maintenance for `test` on its next visit, not a gate.

### Evidence limits

- **No full suite on the current tree.** The last full run (6158 of 6161)
  preceded the fixture repair, the `test` cells, and the RQ-1 cell. Since
  then there has been one focused run of 18 tests, with 4 intended REDs, and
  the typecheck crate tier (940 of 940).
- Before the commit, one `cargo nextest run --no-fail-fast` must show exactly:
  - IR-1, BN-1 and the RR-1 cell RED;
  - the two older REPL cache cells either GREEN or RED only at their RR-1
    trace sites.

  Any other RED is a regression.
- DB-1's X1 and X2, and the clause-arm rejection, have module-seam pre-fix
  evidence only.

### User disposition of PM-1 — 2026-09-27

The user deferred the host–DLL version-alignment protocol to a future sprint
and prioritised RR-1 now. [ACT-0993](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/actions/ACT-0993-platform-dll-version-alignment-protocol.md)
carries the requirement, risk and completion evidence. This supersedes the
earlier pending future-versus-now question; it does not establish safe loading
of incompatible DLL layouts.

## RR-1 correction — evidence allocation (2026-09-27)

Governs the face (i) correction in [int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module)
(*restore before load*, *one load entry*) and the face (ii) remeasurement that
the [face (ii) decision](#defects-and-questions-for-the-user) sequences after
it. No residual is accepted here.

**Pre-fix baseline (reused, not re-run).** Recorded in
section RR-1 of `.local/s122-batch-followup-test-result.md`, on the same fixture and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
harness: committed cell RED in 10 of 10 runs; subject sessions alone 97 of
400 failed (a classified 200: 20 face (i), 21 face (ii)); `c`-first control
9 of 400, all face (ii); under whole-binary load 27 of 200 face (i); rewrite
cell 5 of 30 at `cache.rs:2638`. No isolated pre-fix build exists, so
post-fix runs compare with these counts; timing and machine load are not held
constant.

**Session faces.** Every allocation below classifies each REPL session:

| Face | Observation |
|---|---|
| (i) | stdout contains `unresolved symbol` |
| (ii) | terminated by a signal, with no `unresolved symbol` |
| hang | the harness timeout fires; a stranded hold is the plausible cause |
| other | any other failure of the cell's session predicate |

**Allocations.**

| ID | Class | Condition | Wrong outcome it discriminates | Layer and cost |
|---|---|---|---|---|
| M-1 | Maintenance | The committed RR-1 cell's failure message counts faces (ii), hang and other beside (i). Its pass predicate is unchanged | A face (ii)-only RED read as a face (i) regression | `test`, one message change |
| A-1 | Acceptance, face (i) | Zero face (i) sessions across E-1 and E-2, and the rewrite cell passes 30 of 30 under E-2 | The claim ignores the hold, or a path still loads before the walk | `test`, e2e stress, about 1 min |
| F-1 | Safety fence | Zero hang sessions across E-1, E-2 and C-1 | A hold stranded on some exit path hangs the REPL or `--run` | Same runs; U5 is the module seam |
| O-1 | Diagnostic observer | Face (ii) counts and rates on the corrected build, for the subject, the expression-turn cell and the `c`-first control | — (decides whether C-1 runs) | Same runs |
| C-1 | Diagnostic observer, conditional | Runs only when O-1 records at least one face (ii) session. See *C-1* below | A readiness-independent crash taken for the readiness lead | `test`, e2e, about 1 min |

- **E-1 (alone).** The RR-1 subject and a temporary `c`-first control cell,
  run together, `--stress-count 20`: 400 sessions each.
- **E-2 (under load).** The whole `cache` binary, including that temporary
  control, `--stress-count 30`: 600 subject sessions, and 30 runs each of the
  rewrite and expression-turn cells.
- **A-1 strength.** At the pre-fix face (i) rate of about 10%, zero in 1000
  sessions has probability below 10⁻⁴⁰; zero rewrite failures in 30 at 1 in 6
  has probability about 0.004.
- **Module evidence (`dev`, as designed).** U1–U6 and the planted-hold
  detection proof at `src/scheduler/tests.rs` discriminate the claim
  predicate. They are the red-to-green record for the hold, because the
  committed cell cannot turn GREEN while face (ii) remains.
- **One load entry.** No e2e cell is allocated. The RR-1 fixture defines no
  macro, so it never reaches the recogniser, and no recogniser failure has been
  observed. A claim-operation unit row cannot show that every loader calls the
  claim. `design`(int) and `dev`(src) settle that grade; a loader that accepts
  only a scheduler-minted claim value makes a bypass fail to compile.

**C-1 — readiness-wait control.** It tests the source-read lead in
[int §16.0](../../design/int/int.md): a cache-hit import returns without
waiting for in-memory readiness, and the next turn calls through the restored
module's GOT.

| Session | Stdin |
|---|---|
| Subject | `(import [a [g]])`, `/run-tests a`, `/run-tests c`, `(g)`, `/quit` |
| Timing control | the same, with both `/run-tests` naming a module that is not registered, so the `is_registered` guard skips the wait |

- **Size.** 1000 sessions each, alone.
- **Supported:** subject 0 face (ii) and control at least 5. Route the
  attribution *REPL execution before in-memory readiness* to `design`(int).
  **Refuter:** any subject face (ii).
- **Not discriminated:** both below 5. The delay of two added turns explains as
  much as the wait.
- **Refuted** or **not discriminated:** face (ii) stays unattributed.
  Observation that survives the signal becomes the user's choice through
  `sprint` (core-dump capture or an unbuffered trace mode).
- **Seam observation, when it costs nothing.** If the kernel log is already
  readable without a setup change, record each face (ii) crash's faulting
  instruction address. An address near zero is consistent with a call through
  an unpopulated slot; an address in a mapped JIT or object range is not.

**Not allocated.** The fresh-dependency residual (int §7.1), the
`contains_key` over an empty seeded table, and the rewrite cell's assertion
of import success stay open and unaccepted. The last is revisited only if the
rewrite cell fails in E-2.

**Before commit.** [Readiness correction — before commit](#readiness-correction--before-commit)
governs.

## RR-1 face (ii) — attribution and readiness-correction evidence (2026-09-27)

Governs the next `src/` correction: the face (ii) readiness fix plus review
R-1 and R-2 of the restore-before-load change. Authority: [int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module)
and §16.0 RR-1, `repl/spec/14-file-watching.md` §14.7 (the cell's trace),
and the REPL/`--run` parity rule. `design`(int) chooses the seam and covering
set; the conditions below do not.

### Executed evidence — adequacy

QA matched the three log hashes to `test`'s report and re-tallied each log.
The counts agree.

| Population (corrected build) | Sessions | Face (i) | Face (ii) | Hang | Other |
|---|---|---|---|---|---|
| Subject, alone (E-1) | 400 | 0 | 15 | 0 | 0 |
| `c`-first, alone (E-1) | 400 | 0 | 56 | 0 | 0 |
| Subject, under load (E-2) | 600 | 0 | 36 | 0 | 0 |
| `c`-first, under load (E-2) | 600 | 0 | 62 | 0 | 0 |
| Expression-turn cell (E-2) | 30 runs | 0 | 4 runs | 0 | 0 |
| C-1 subject, waits on `a` and `c` | 1000 | 0 | 0 | 0 | 0 |
| C-1 timing control | 1000 | 0 | 31 | 0 | 0 |

- **A-1 met.** Zero face (i) in 1000 subject and 1000 `c`-first sessions.
  The rewrite cell passed 30 of 30 runs.
- **F-1 met.** Zero hangs in 4000 RR-1-fixture sessions.
- **M-1 delivered.** The RR-1 cell's assertion is at `tests/cache.rs:2779`.
- **C-1 supported.** Both sessions have the same number of turns. At the
  control's rate, zero in 1000 has probability about 2 × 10⁻¹⁴.

**Attribution — supported by a discriminating control, not observed at its
seam.**

- **Mechanism:** a REPL turn executes into a cache-restored module before
  that module's in-memory load has completed.
- **Source:** the cache-hit import arm (`src/process_form/dependency.rs`,
  `try_cache_hit_load` then `install_imports` then `continue`) returns with no
  wait. The fresh path waits through `register_dep_for_eval`, and `--run`
  waits for every module.
- **Limit:** no fault address was captured. The seam state, such as an
  unpopulated slot or unloaded code, is inferred rather than observed.
- **Refuter:** any face (ii) session in the corrected populations of
  [Readiness correction — evidence delta](#readiness-correction--evidence-delta).
- **Entry point:** the §7.1 cache-hit flow has no readiness step before a REPL
  turn continues, and the import arm realizes that flow.
- **Defect class:** `shared-state-write-race`, as for face (i).

**Double-restore lead — observed absent.** `CRANELISP_MODULE_TRACE` writes
unbuffered, so its output survives the signal. Across the 104 first-failure
face (ii) sessions in the three logs, each module logged exactly one
`cache hit` line. Review lead 1 is therefore not the mechanism of these
crashes.

**`test` observations.**

1. **`c`-first rate reversed after face (i)'s fix.**
   - Pre-fix and post-fix runs had different timing and load, so the change
     is not attributed.
   - The reversal is consistent with a readiness window that the hold moved.
   - No evidence is added; the correction must drive both populations to
     zero.
2. **The committed cell is no longer reliably RED.**
   - At 3.75% per session, 20 sessions detect a regression about half the
     time.
   - S-2 and M-2 below resolve this.
3. **Line numbers.** Superseded by M-1's location above.

### Review findings — classification

| Finding | Class and risk | Disposition |
|---|---|---|
| R-1: an unwinding loader strands the recogniser's claim | Safety fence (F-1's hang invariant). Confirmed at source: the recogniser calls `handle_cached_codegen` with no `catch_unwind`, while the ladder has one. The loader's `Err` path already reports failure. Low likelihood, REPL or `--run` hang. It regresses uncommitted work | Required in this `src` visit. Evidence U-R1 |
| R-2: *one load entry* is graded beyond its evidence | Grade truthfulness, not an observed defect. Both production loaders take the claim today | QA decides. Allocate no recogniser row and no e2e. The grade must be either structural or asserted with a falsifier. **Structural:** a loader accepts only a claim value that the scheduler mints. `review` confirms the constructor's privacy; a compile-fail test is not allocated. **Asserted:** use review's `CRANELISP_GOT_TRACE` falsifier, recorded as debt. Structural is preferred because the same value can close R-1 |
| A-1: the hold spans the walk only by a named binding | Maintenance | `dev`'s discretion. M-1's face count detects a face (i) regression, as the green cell will once face (ii) is fixed |
| A-2: the failed-load wait row never waits | Weak `dev` module witness | U-R1 parks the waiter first. If U-R1 does not cover it, `dev` repairs the row or narrows its name |
| A-3: *Pending* for a state that is not a cached object | Unreachable, per review | No evidence. The bound's wording belongs to `design`(int) |
| A-4: `try_claim_cached_load` has no production caller | Maintenance | `dev`'s discretion |
| Lead 1: a concurrent double restore replaces a table | Intake candidate | Absent from every inspected crash (above). Not in this fix |
| Lead 2: a failed load leaves GOT slots pointing into freed memory | Intake candidate, unobserved | Not in this fix |

### Readiness correction — evidence delta

**Condition RC.** A REPL turn that reaches code in a cache-restored module
executes only after the in-memory load of every module that code can reach
has completed. If one of those loads fails, the turn reports the failure and
executes nothing.

| ID | Class | Condition | Wrong outcome it discriminates | Layer, owner, cost |
|---|---|---|---|---|
| U-RC | Acceptance (mechanism) | Rows at the seam that carries the wait, each waiting row bounded by a timed receive: (a) a held or claimed load blocks the wait until that load completes; (b) the same holds for a load outstanding from an earlier registration after a later one has completed; (c) a failed load returns its error and no readiness, on every call; (d) control: no outstanding cached load, including a fresh registration, causes no wait. The wait has no pre-fix form, so planted faults arm the rows: treating held and claimed loads as settled turns (a) and (b) RED with (d) GREEN; ignoring failure turns (c) RED | The wait covers only the newest or named load, or execution proceeds after a failure | `dev`(src) module rows |
| E-RC | Design record | `design`(int) enumerates every eval-path cache-hit entry and states whether the wait covers it. Entries include import, qualified-reference autoload (`drive_module_dep`, which awaits only the named module), export, submodule and prelude. U-RC grades one convergent seam. An entry left uncovered is a named residual | A per-entry correction misses an entry | `design`(int); no test |
| A-RC | Acceptance, face (ii) | Rerun E-1 and E-2 with `c`-first as S-2. Face (ii), face (i), hang and other must all be zero across 2000 sessions. The expression-turn cell must pass 30 of 30 in E-2 | The fix closes the named window but not the mechanism | `test`, about 2 min, the same commands |
| S-2 | Safety fence | A permanent `c`-first sibling of the RR-1 cell: the subject with `(import [c [f]])` prepended, the same predicate and 20 sessions, and a face-counting message. It carries `class=shared-state-write-race` and its locus is the cache-hit import arm | A regression that waits only for newly restored modules. The sibling detects about 95% per run, against the subject's 53% | `test`, about 1 s per run |
| M-2 | Maintenance | Restate `RR1_SESSIONS`' "one in four" claim as the measured rates. At closure, add `fixed=` and use the past tense | A stale reliability claim hides the detection gap | `test`, comment only |
| U-R1 | Safety fence | A claimed load that fails, including by unwinding, leaves the module failed and unclaimed, and a waiter parked beforehand wakes with *Unavailable*. The shared path that both entries use carries it | The claim is stranded, and later waits hang | `dev`(src) module row. A red on the current source, via a waiter timeout, or a planted fault on the new mechanism |

- **Red record reused.** The E-1, E-2 and C-1 counts above come from the
  build that this correction changes. They are the pre-correction baseline
  for condition RC and A-RC, and no pre-correction rerun is needed. U-RC and
  U-R1 test new mechanism that cannot run on the current source; their
  planted faults are their detection record. S-2's red is the temporary cell's
  (20 of 20 iterations in E-1, 25 of 30 in E-2), provided that S-2 matches
  its specified fixture, stdin, predicate and count.
- **A-RC strength.** Zero in 2000 bounds the residual per session at about
  0.15% (95%). The pre-correction rates were 3.75% to 14%.
- **Stop.** On any face (ii) session, the attribution is incomplete: stop, and
  make no further correction. The next observation tool is then the user's
  choice through `sprint`, either core-dump capture (an environment change)
  or an unbuffered trace. On any hang, F-1 has failed.
- **Not allocated:**
  - a recogniser row or e2e;
  - a committed compile-fail test;
  - an e2e for the failed-load refusal. Reaching it needs a forced loader
    failure; the readiness value already prevents execution, and U-RC (c)
    carries the refusal;
  - a larger session count;
  - fault-address capture;
  - leads 1 and 2;
  - the fresh-dependency residual and the other items above that remain
    open and unaccepted.

### Readiness correction — design reconciliation

[int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module)
*load before execution* realizes condition RC with one wait, global over
cached loads, before every REPL code-running step.

- **Condition RC stands.** The design waits and refuses more widely than RC
  requires. The conditions above do not narrow it. Refusing unrelated steps
  while a failed cached load stands is design behaviour, carried by U-RC (c)
  and reported to the user; it is not an accepted residual.
- **E-RC discharged.** The §7.1 coverage table covers all seven cache-hit
  entries on both threads, including qualified-reference autoload. The
  conditional autoload probe is not required.
- **Structural grades.** R-2 (every load holds a claim) and every REPL
  code-running step passing the wait are structural. `review` confirms that
  the claim and readiness values have no constructor outside the scheduler.
  `dev` records, then reverts, two compile errors in the change set: the
  recogniser calling the loader without a claim, and expression execution
  without readiness. These are detection observations, not committed tests.
  The REPL's test commands execute only through `run_test_by_name`, whose
  sole caller is `format_test_run`; readiness required at either holds the
  grade for today's callers.
- **Named exclusions.** The five *Not covered* residuals in §7.1 (fresh work
  in flight, installed but not registered, forgotten failed load, macro
  clause execution, claim and re-registration) are open, unaccepted and
  unobserved. None is the
  demonstrated RR-1 mechanism, and none changes this correction's
  readiness. Each carries its §7.1 falsifier. Under *Stop*, a face (ii)
  session in A-RC is checked against the second exclusion through its
  module trace.
- **Hang residual.** U-RC completes loads by hand. That the priority ladder
  claims every claimable load in production is observed by F-1 through
  A-RC and by the full suite's warm-cache REPL cells.

### Readiness correction — before commit

- Run one full suite on the final source. The only REDs allowed are BN-1 and
  IR-1; the RR-1 cell, S-2 and the expression-turn cell must pass.
- A single passing run is necessary but not sufficient; A-RC carries the
  statistical acceptance.
- Until the correction lands, the RR-1 cell may be RED only by face (ii), and
  the expression-turn cell may fail only by face (ii) at `tests/cache.rs:2630`.

### Readiness correction — adequacy (2026-09-27)

**Adequate.** Condition RC, R-1 and R-2 are met on the delivered tree. No
blocking finding and no failed condition remains. Opening the logs and
sources confirmed every hash and count that `test` and `dev` reported.

| ID | Class | Result | Evidence |
|---|---|---|---|
| A-RC | Acceptance, face (ii) | Met. Zero sessions of any face across 1000 subject and 1000 `c`-first sessions. The expression-turn and rewrite cells passed 30 of 30. Pre-correction: 15, 56, 36 and 62 face (ii) sessions in the same four populations | `.local/s122-rr1-final-e1.log` (20 of 20 iterations), `.local/s122-rr1-final-e2.log` (30 of 30, 72 cache tests each) | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| F-1 | Safety fence | Met. Zero hangs. Production claim liveness is observed through these sessions, the expression-turn cell and the full suite's warm-cache REPL cells | Same logs |
| U-RC, U-R1 | Acceptance, safety fence | Met. Plants 1–3 turned the predicted rows RED with the negative rows GREEN; all rows pass on the final source | `dev` plant logs; library tier 854 of 854 |
| R-2, readiness | Structural | Met. The claim and readiness values have no constructor outside the scheduler. The recorded compile errors are plants 4a and 4b (`E0061`), and 4a′ and 4b′ (`E0451`) | Review; plant logs |
| S-2 | Safety fence | Delivered. `tests/cache.rs::cache_repl_import_of_callee_module_then_restored_caller_evaluates` | See below |
| M-2 | Maintenance | Delivered. The stamps have no sha until the commit | See below |
| Before commit | — | Met. The full suite ran 6185 tests: 6183 passed, and only BN-1 and IR-1 failed. The RR-1 cell, S-2, the expression-turn cell and the rewrite cell passed | `.local/s122-rr1-final-full.log` | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**S-2 and its reused red.**
- The subject and sibling share one helper,
  `rr1_sessions_show_11(stdin)`. The helper is the committed loop, fixture,
  trace variables, predicate, count and face count, with the stdin passed in.
  The diff changes only the stdin and the failure message.
- The sibling's stdin is exactly the specified one. The temporary control was
  a copy of the same committed loop with this stdin. The only differences are
  the message and where the stdin comes from.
- So the temporary cell's red is S-2's red: 20 of 20 iterations RED alone,
  and 25 of 30 under load. This rests on the postfix report's description and
  logs, because the temporary source was removed. No pre-correction rerun is
  needed.
- The sibling's locus, `dependency.rs::handle_import`, holds the cache-hit
  import arm. The subject keeps its face (i) locus.

**M-2 wording.** The stated rates match the recorded counts: 3.75%, 6.0%,
14.0% and 10.3%. "RED about half the time" summarises the computed 53% for
the subject. Observed, the subject was RED in 7 of 20 runs alone and 24 of
30 under load.

**Limits.**
- The zero-in-2000 bound, about 0.15% per session at 95%, holds only under
  this machine's timing.
- The face (ii) mechanism is supported by a discriminating control and by
  its removal: after the correction, no session failed. It is not observed at
  its seam, because no fault address was captured.
- The four earlier exclusions, the fresh-dependency residual and leads 1 and 2
  remain open and unaccepted. This fixture reaches none of them.
- The FR-1 doc-comment repair to `src/scheduler.rs` came after the executed
  evidence. It changes no behavior and needs no rerun.

**Review findings.**

| Finding | Classification |
|---|---|
| FR-1, FR-2 | Record repairs. The mechanical handoffs are applied (`.local/s122-rr1-mechanical-repairs.md`). No evidence changes | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| FA-1: a claim is not bound to its registration | QA intake, a candidate residual. It is not RR-1 work. Checked at source: `re_register_module` resets a `TypecheckDone` module that may still be claimed. The loaded completion is unguarded and sets `inmem_done` on the fresh registration, which satisfies the named-module and all-module in-memory waits. The unguarded completion predates RR-1, which does not introduce this path, and A-RC includes no watcher edit. Unobserved. It is recorded as the fifth §7.1 exclusion, with its falsifier. Lowest discriminating layer when scheduled: a `dev`(src) scheduler row that re-registers a claimed module and then completes the stale claim as loaded. The row pins the state transition, but it cannot show harm; harm needs the watcher e2e in the falsifier. Allocate neither row until `design`(int) decides whether completions are bound to the registration |
| FA-2: a parked waiter is inferred from 100 ms | Advisory. No evidence allocated. A lost wake alone escapes detection only when the waiter fails to park within 100 ms. `dev` may acknowledge it |

**Stamps.** The correction is committed at `236aa44d`; the
[final `test` visit](#final-test-visit-t-f) appends it to both RR-1 stamps.

## Final basket — BN-1, IR-1, AD-6 and cleared coverage (2026-09-27)

Governs the user-approved batch after checkpoint `236aa44d`. Basis:
`.local/s122-rr1-final-full.log` (6185 run, 6183 passed, 1 skipped; only the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
BN-1 and IR-1 cells fail) and the RED records in
`.local/s122-batch-followup-test-result.md`. Designs: <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
[typecheck §9.1.1](../../design/typecheck/typecheck.md#911-impl-existence-is-keyed-by-the-receivers-identity)
(`.local/s122-bn1-design-result.md`) and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
[int §6.9](../../design/int/int.md#69-bare-module-names-in-import-and-export)
(`.local/s122-ir1-design-result.md`). Neither changes a public API, schema or <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
ABI. No residual is accepted here.

**RED-first and plants.** A module row that runs on the pre-fix source is
observed RED there, and that run is its detection record. A planted fault is
required only for a row whose seam does not exist before the fix. A plant
that recreates behaviour a RED-first row already observed adds nothing.

### BN-1 — impl identity across modules

**Condition BN.** A trait is satisfied at a type only by an impl whose target
is that type's canonical identity, module included (spec §7.3, §8.1). This
holds on every satisfaction route and for dispatch's impl home.

| ID | Class | Condition | Wrong outcome it discriminates | Layer, owner |
|---|---|---|---|---|
| BN-a | Acceptance | The committed cell `spec_07_traits::impl_for_same_named_type_in_another_module_does_not_satisfy_trait_neg`: the subject is rejected as a type error naming `Tr` and `main/U`; control `V` stays a type error | `m`'s impl satisfies `main/U` (today accepted, then a codegen entry-miss) | Existing e2e; red recorded |
| BN-u | Acceptance (mechanism) | §9.1.1's module cells: the step twin, scalar and ADT twins both ways, the located no-impl dispatch error, the home-local `Int` lock-step cell, and route twins for candidate trials and value-position annotations | A route still compares bare names; the scalar identity diverges from registration | `dev`(typecheck); RED before the fix where the program runs on the pre-fix source |
| BN-s | Structural | The keyed probe accepts only an `FQTypeName`, so a bare-name caller does not compile. The scan and the bare-name `impl_module` fallback are deleted | A future caller reintroduces a bare comparison | `review` confirms the signature and the deletions; no committed compile-fail test |
| AD-6 | Acceptance (unchanged, [allocation](#correction-basket--closing-qa-judgment-2026-09-26)) | The clause-arm rejection cell, in the same visit: rejected, naming `Ts`, `U`, `x` and `f`, not `f__v1`; no clause span pinned | The settlement check stops visiting clause registrations | `dev`(typecheck). Detection is the recorded variant, accepted under the discard mutant and rejected on the real source (`.local/s122-batch-typecheck-rq1-dev-mutant.log`); no rerun | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **No new e2e.** Every route converges on the one probe (BN-s), and a
  rejected program never reaches codegen, so a declared-bound or value e2e leg
  would repeat BN-u through a costlier layer.
- **R1, scalar drift** (a wrong-reject of every scalar impl): loud; measured
  by the lock-step cell and the full suite's `stdlib_conformance`, examples and
  exemplar cells.
- **Lead, not allocated:** `cranelisp-types`' `get_impls_for_type_chain`
  compares bare names, so `/info main/U` may list `m/U`'s impl. Display
  face, unexecuted. Falsifier: that listing in a session holding both types.

### IR-1 — bare module names in `import` and `export`

**Condition IR.** In `import` and `export`, a bare module name reaches the
current module's child only when that module declares `(mod name)`, whatever
else is loaded; otherwise it resolves as the qualified position does (spec
§8.11.2 item 1, §8.11.2.1, §8.5.4 item 2).

| ID | Class | Condition | Wrong outcome it discriminates | Layer, owner |
|---|---|---|---|---|
| IR-a | Acceptance | The committed cell `spec_08_modules::import_and_export_of_undeclared_file_backed_child_resolve_to_root_module`: both subjects exit 99; both `(mod q)` controls exit 11. R1-V's cell and §6.9's named controls stay GREEN | The undeclared file-backed child wins | Existing e2e; red recorded |
| IR-u | Acceptance (mechanism) | §6.9 rows 1–6. The resolver rows are new seams, armed by planting file-backed capture; rows 2–6 run RED-first where their pre-fix seam exists | A reader keeps the raw spelling or the installer ladder | `dev`(src) |
| IR-s | Structural | The resolver takes only the referring module, its declared children and the spelling. With no table, filesystem or load-state input, a registered or file-backed child cannot capture a name | A registered-arm survivor | `review` confirms the signature and the deletions |
| IR-o | Acceptance | Two legs in IR-a's cell, both in the declared shape (`a` declares `(mod q)`, required exit 11): **root first**, `main` imports `[q [anchor-99]]` before `[a [h]]`; **alias**, `a` imports `[(q qq) [g]]` and calls `(qq/g)` | Silent binding of the wrong module, predicted today (exit 99): the installer ladder binds a loaded root `q`, or the alias keeps the raw spelling. IR-a's controls never have root `q` loaded or an alias | `test`, final visit; about 0.1 s each. Pre-fix e2e state unobserved; rows 2 and 5 carry it |

- **Not allocated at e2e:** §6.9's false-cycle lead (a loud wrong-reject;
  row 4 pins it) and the watcher readers (asserted with §6.9's falsifier).
- **Candidates, not allocated:** `super` capture by a child declaring its
  parent's name; the prelude test by spelling; `handle_export`'s fast path
  without `is_typechecked`. Each stays open with §6.9's falsifier. Whether
  §8.11.2.1 spans REPL turns is a `spec` question through `sprint`.

### Cleared coverage — re-judged

| Row | Judgment | Band (applied unless stated) |
|---|---|---|
| spec §10.12.8 item 4 | **Restored.** The unchanged first sentence is evidenced on direct branches. The changed contrast clause is §10.12.7 item 5's obligation, which stays uncovered under ACT-0977 | `[Tested+Neg …]` naming the two side-effect-absence cells and the permit-release cell |
| spec §10.12.10 cancel-on-disconnect | **Not restorable; carried.** No platform provides a disconnect-detection effect, so no legitimate program can construct the pattern. The web survivor test observes only continued service | `[Uncovered S122 — … carried by ACT-0977]` |
| spec §10.12.10 graceful shutdown | **Not restorable; carried.** No shutdown-signal effect exists, and the pattern composes §10.12.7 item 5, which is unevidenced and not realised | As above |
| Appendix A `discover-tests` | **Not restorable from existing tests.** Evidenced: the direct-vector result, pair shape and callables, and signature exclusion. Unevidenced: empty-vector scope, named-only search, no import traversal, the FQ name string, `--run`, and the absence of sugar forms. Two clauses stay open outside this batch: the discovery-time warning (source-read absent; ACT-0986) and the `--link` clause, where the spec and the committed link test disagree and the user holds the correction (ACT-0988) | Stays cleared until DT-1 passes; then `[Tested+Neg …]` naming the existing and DT-1 cells, with those two clauses named as unevidenced |

**DT-1 (`test`, e2e, `tests/spec_12_runtime.rs`, predicted GREEN).**
A file module `h` defines an eligible `test-h` and `(defn find [] (discover-tests []))`;
the REPL's `user` imports `h` and defines an eligible `test-u`.

| Leg | Required | Wrong outcome |
|---|---|---|
| `(find)` from `user` | exactly `"user/test-u"` | lexical scope (`h`), every module, or a bare name |
| `(discover-tests ["h"])` | exactly `"h/test-h"` | the current module is added |
| `(discover-tests ["user"])` | `h/test-h` absent | scope follows imports |
| `--run`, named module | the entry program's count as its exit code | the extern resolves only in the REPL |
| `(discover-tests)` and `(discover-tests "user")` | each a type error, no value | a retired special-form or sugar arm |

- **Stop.** Any RED is defect intake under ACT-0986, reported and not fixed in
  this batch; the row then stays cleared.
- **Not allocated:** the warning and `--link` clauses (above), and REPL §16.3,
  whose `[Uncovered S122]` tag QA may re-judge once DT-1 exists.

### Final `test` visit (T-F)

One visit after both `dev` visits release the tree:

1. IR-o and DT-1.
2. Append `fixed=S122/<sha>`, keeping every `locus=` token. Provenance was
   derived from Git and the recorded REDs:

   | Commit | Cells |
   |---|---|
   | `94486f24` (dependency record) | `tests/cache.rs`: the `cache_dep_{signature,layout}_change_under_cached_importer_matches_uncached_{run,link}` cells (committed RED at `5b1a843b`), `cache_dep_change_through_unchanged_reexporter_matches_uncached_run`, `cache_dep_change_after_importer_rebuilt_over_restored_reexporter_matches_uncached_run` |
   | `bc675d86` (callee walk; stamped `fixed=S122` there) | `cache_fq_only_dependency_change_under_cached_importer_matches_uncached_run`, `cache_fq_only_dependency_change_not_imported_by_entry_matches_uncached_run` |
   | `56e4d2e1` (FT-1 and FT-2 committed RED through `bc675d86`; FT-3, FA-1 and FB-1 added with the fix, pre-fix REDs logged) | `tests/cache.rs::fq_type_only_reference_loads_its_module_on_a_fresh_compile`; `tests/spec_08_modules.rs`: `fq_type_annotation_alone_loads_its_module`, `fq_type_annotation_through_alias_only_import_loads_its_target`, `fq_value_annotation_neg_missing_module_rejected_unloaded_trait_accepted`, `fq_param_trait_annotation_resolves_in_named_module_neg_not_captured_by_bare_trait` |
   | `236aa44d` | RR-1's two cells; LD-9 `cache_qualified_macro_head_with_empty_expansion_change_matches_uncached_run`; R1-V `qualified_name_to_undeclared_registered_child_resolves_to_root_module`; DB-1 `declared_trait_bound_is_checked_at_the_call_site` |

   BN-1 and IR-1 take `fixed=S122` once GREEN; the commit step appends the
   sha. The two `tests/agent.rs` S122 lines are not stamped: the agent lane is
   absent from the default log and their provenance is unverified.
3. Move remaining present-tense defect framing to the past tense. AD-7's
   residue is the §8.2 D3/D4 banner in `tests/spec_08_modules.rs` ("FAILING-NOT-IGNORED",
   the owning-crate guess), D3's "Today this FAILS" and its superseded inline
   FIXME token. Both cells pass.
4. `spec_link_check.py` and `spec_coverage_reconcile.py` report no new finding.

### Replay and gates

- **`dev`**: the release gate for each touched crate; module REDs logged
  before each fix; `public_api_relocations` unchanged unless the user gate
  approved a delta.
- **One full `cargo nextest run --no-fail-fast`** on the final tree, after
  T-F: zero failures. Any RED is a regression.
- **RR-1 replay (`test`, about 1 min).** §6.9 changes Pass 0 in
  `handle_import`'s module and the restore walk in `cache_restore.rs`, beside
  RR-1's cache-hit arm. After `dev`(src), rerun E-1 (`--stress-count 20` over
  the RR-1 cell and S-2): zero failures of any face. A single full run detects
  a regression with about 53% (subject) and 95% (S-2) probability; at the
  pre-correction rates, E-1's 20 runs miss one with probability below 10⁻⁶.
- **Bands, `qa`, after the full run:** §7.3 cites BN-a and §8.11.2 cites IR-a,
  each dropping its `[S122 …]` tag; §8.11.2.1 cites IR-a and R1-V. Appendix A
  and REPL §16.3 carry partial bands while DT-1's `--run` leg is RED
  ([adequacy](#final-basket--adequacy-2026-09-27)).

### Final basket — adequacy (2026-09-27)

Basis: `.local/s122-final-test-result.md` and its logs (`full.log` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`8e572320…`, `e1.log` `43f1f99e…`); the dev and review results for BN-1 and
IR-1. The tree hashed before the full run matches the reviewed sources.

**Judgment: adequate for BN-1, IR-1 and AD-6.** No acceptance blocker in the
approved batch. One discovered defect (DT-1 `--run`, below) needs the user's
Phase 5 disposition; it does not trace to the batch.

| Condition | Class | Result |
|---|---|---|
| BN-a | Acceptance | GREEN; the `V` control stays rejected |
| BN-u | Acceptance (mechanism) | Seven cells RED on the pre-fix source for the stated reason, GREEN after. The plant was not run: it recreates what those REDs observed |
| BN-s | Structural | Confirmed by review, with its limit: a new hand-written scan still compiles. The nearest such code is review AD-c's two dead enumeration pairs |
| AD-6 | Acceptance | GREEN; detection is the recorded discard-mutant variant |
| R1 (scalar drift) | Safety fence | The `Int` lock-step cells and the full suite's `stdlib_conformance` 17/17, `examples` 4/4 and `exemplar` 4/4 are GREEN. `Float`, `Bool` and `String` are measured by the full suite only |
| IR-a, IR-o | Acceptance | All six legs GREEN. IR-o's pre-fix e2e state is unobserved; IR-u rows 2 and 5 carry detection |
| IR-u | Acceptance (mechanism) | Six rows RED first; the resolver and installer rows detected plants A and B; 139/139 after |
| IR-s | Structural | Confirmed by review. Which declarations each caller passes is asserted, checked against §6.9's table |
| RR-1 replay (E-1) | Safety fence | 800 sessions, zero failures of any face |
| Full suite | Acceptance gate | 6201 run, 6200 passed, 1 failed, 1 skipped. The failure is DT-1 `--run`, a guard traced to ACT-0986. The skip is the ignored `concurrency_spark` CPU-floor benchmark, a diagnostic observer outside this batch |
| Stamps and tense | Maintenance | 19 stamps and IR-1's `fixed=S122` applied with byte-identical `locus=` tokens; BN-1 and IR-1 take the commit sha |
| `spec_link_check.py`, `spec_coverage_reconcile.py`, `check_documents.py` | Maintenance | 0 mis-cited; 0 unresolved and 0 cleared; 0 findings |

**DT-1 `--run` — defect intake (ACT-0986).**

- **Observed.** `--run` of an entry module with three eligible tests returns
  an empty vector: exit 0, no diagnostic. The same file in the REPL
  discovers its tests (same binary, `test`'s mode control). The REPL legs
  and negatives are GREEN.
- **Authority.** Appendix A (since S76) and REPL §16.6 state that the
  extern resolves in REPL and `--run`. The later approved direction
  (ACT-0988) moves test-harness capability to an explicit `--test` mode and
  gives `--run` release capabilities; release (`--link`) refuses discovery by
  name. It is unimplemented and not yet specified.
- **Classification: a confirmed `mode-divergence` defect against current
  text.** A silent empty vector conforms to neither authority: the current
  text requires discovery; the approved direction's analogue is a named
  refusal. The divergence is not the batch's: neither diff touches
  `src/eval.rs`, `src/pipeline.rs` or `src/session_v4/test_runner.rs`.
- **Mechanism: provisional.** The extern's null-state empty return is designed
  and unit-pinned (`extern_returns_empty_vec_when_no_session`); the sole
  runner-state install is the REPL eval arm (`src/eval.rs`). Falsifier: a
  `--run` in which the runner state is installed and the result is still
  empty. The `locus=` token stays provisional until the remedy is chosen.
- **Remedy is a user choice, not QA's.** Installing runner state for `--run`
  conforms to current text but builds a capability the approved direction
  relocates. A `--run` refusal needs a `spec` amendment and ACT-0988's
  harness and REPL policy first.
- **Coverage attribution.** The `--run` clause never had an executing cell;
  the S77 tag was a schedule. Clearing and re-judgment exposed it as designed.
- **Band.** Appendix A is re-judged to an explicit partial carry naming the RED
  and both open clauses; REPL §16.3 likewise.

**IR-1 review intake.**

| Item | Classification | Route |
|---|---|---|
| A1: row 1's `(mod q)` leg is `Private` | Weak `dev` module witness; low risk. The resolver ignores visibility, and a public `(mod q)` is exercised by parsed rows 3–4 and IR-a | `dev`(src), carryable |
| A2, A3 | Memory accuracy and fixture duplication | `dev`(src), carryable |
| A4: stale declarations | Candidate residual, unobserved. Resolution and enrollment read one declaration list, so IR-1 adds no divergence between them. Whether a reload or failed turn drops a declaration is unsettled. Falsifier: a reload that removes `(mod q)` and still binds `a.q` | Carried with L2 |
| A4: pre-fix caches | Residual, bounded. `CRANELISP_BUILD_ID` is `<version>+<git sha>` (`crates/cranelisp-backend/build.rs`), so only uncommitted builds on `236aa44d` share a pre-fix cache. No released artefact is exposed | Recorded; no evidence |
| L1: inline-body `mod` after its `import` | Unobserved lead. Resolution conforms; the load may fail loudly (`module 'a.q' not found`) on first compilation. Not a regression. Spec §8.2.2 does not settle same-cluster order for an inline body. Falsifier: review's `--run` fixture | `design`(int): confine §6.9's "form order has no effect" to resolution, or record the load edge |
| L2: a failed turn's `(mod q)` persists | Unobserved lead. REPL §18 atomicity covers callable units and impls, not module declarations. IR-1 makes a leaked declaration decide import resolution; the face is loud when the child file is absent. Falsifier: review's two-turn fixture | `spec` via `sprint`, beside ACT-0995; no behaviour chosen |

**BN-1 review leads.** AD-a (now measured by the full suite; a structural
registration key is optional), AD-b (renderer face, unexecuted; falsifier in
the review), AD-c (dead bare-name scans) and AD-d stay leads for
`design`(typecheck) and `dev`(typecheck).

**Maintenance lead (`test`).** Present-tense defect framing remains on passing
cells in `tests/spec_08_modules.rs`, at the lines listed in the `test`
report. It lets a future regression pose as a known guard. Bounded cleanup;
not an acceptance condition.

### ACT-1001 P-1 permanent reproduction — 2026-09-27

- `tests/spec_08_modules.rs::dotted_member_under_ambiguous_trait_parent_is_rejected_neg`
  is RED: subject exit 104, passing prelude/qualified controls 104/5.
  The ACT-1000 neighbour passes; focused result is one pass, one intended
  failure on binary `e8c43e58…29bbf3`. No production change or full rerun.
- The bare-head impl control succeeds without the import and rejects with
  `unknown trait: T` when imported and prelude parents coexist.
- The §8.5.2 band now cites the permanent RED. ACT-1000 remains accepted.

### ACT-1001 P-1 fix readiness — 2026-09-28

The user ruled fix. The full allocation is in
ACT-1001 P-1 readiness.

- **Locus.** The prelude-precedence mechanism is refuted by the bare-head
  control. The locus stays `checker.rs::dotted_member_identity`, where
  `.ok()?` swallows the parent's ambiguity and the literal `T.m` key
  answers. It is provisional until `dev`'s U1 observes it at the seam.
- **Diagnostic.** The cell's `!success()` clause is vacuous, because 104
  and 5 are program exits, and the word `ambiguous` is not spec wording.
  - Condition, acceptance evidence under §8.5.2 and §8.6.5: an exit other
    than 0, 104 or 5, and output listing `prelude/T` and `tm/T`.
  - `test` repairs the assertion mechanically.
- **Module evidence (`dev`).**
  - U1: the trait head, RED first. It is also the mechanism observation.
  - U2: the type-head twin; the prediction is refuted if it is GREEN
    before the fix.
  - One unit leg per consumer if the fix leaves the shared core.
  - The existing same-terminal and member-ambiguity cells guard against
    over-rejection.
- **P-3 intake.** `impl_check.rs::resolve_impl_trait_ref` reports an
  ambiguous impl head as `unknown trait`, which violates §8.6.5's
  alternatives list (`error-swallow`, provisional). This is outside the P-1
  fix, and the user rules fix or defer.

### ACT-1001 P-1 review correction — parent role filter (2026-09-28)

Review F1: the fix judges a dotted parent's ambiguity before retaining only
type and trait candidates (§8.6.5 rule 2), so a parent spelling that also
exposes a same-spelled value candidate is wrongly rejected. The readiness
over-reject guards above did not discriminate this, because none of them
contests a parent spelling with a non-parent role. That is the coverage gap.

- **Condition (acceptance evidence, §8.5.2 and §8.6.5).**
  - A dotted parent retains only type and trait candidates before its
    cardinality is judged.
  - One survivor resolves the member.
  - Two or more survivors are rejected, and the diagnostic lists only
    those survivors.
- **Evidence (`dev`, module layer, RED before the fix).**
  - Type parent: value leg, and pattern leg at `resolve_constructor_entry`.
    The full pattern check belongs to ACT-1002; see the final adequacy
    section below.
  - Trait parent: value leg.
  - Exact-list negative.
  - Each fixture registers the contesting candidate through an ordinary
    `deftype`.
- **No independent e2e.** The decision is one pure function of the scope's
  candidate set. Registration is mode-independent under §8.6.4, and the
  existing e2e guards cover composition.
- **Review F3 (`pending_gap`).** `dev` restores the "always write" contract
  on the dotted early returns, with one unit leg that seeds a stale gap.
  This is module evidence and does not gate acceptance.
- **Review F5 (private parent).** No cell. Both before and after the fix the
  program is rejected; only the diagnostic changed. The F1 filter reuses the
  same candidate resolver, so it transports visibility errors unchanged.

### ACT-1001 P-1 final adequacy (2026-09-28)

**Verdict: accepted.** P-1, review F1 and review F3 are corrected and
adequately evidenced. One condition remains: the narrow core cell below.

| Condition | Evidence | Class | Judgment |
|---|---|---|---|
| §8.5.2 and §8.6.5: an ambiguous dotted parent is rejected, listing both canonical parents | `tests/spec_08_modules.rs::dotted_member_under_ambiguous_trait_parent_is_rejected_neg`: RED at exit 104, then GREEN in the full run. U1 and U2 were RED at the seam, which confirms the locus; then GREEN | Acceptance | Adequate |
| §8.6.5 rule 2: a parent keeps only type and trait candidates before counting | F1-a, F1-c and F1-d were RED before the fix and GREEN after. Their candidate controls pass | Acceptance (module) | Adequate |
| F1, pattern leg: `Qtok.Qa` resolves through `resolve_constructor_entry` | F1-b's recorded RED was `Ambiguous` at this call. The narrow core cell is **owed** | Acceptance (module) | Adequate once the core cell is GREEN in a focused run |
| F3: dotted exits clear `pending_gap` | `dotted_value_outcome_clears_a_stale_pending_gap`: RED, then GREEN | Module evidence | Adequate |
| Over-reject guards | U-cells, the pattern cell, the dispatch cell, the unique-parent cell, the ACT-1000 cells and the `same_named_ctors_dotted_*` e2e cells | Safety fence | GREEN |

- **Full suite.** Run on `0272a5d9` plus the dirty tree: 6251 run, 6249
  passed, 1 skipped.
  - The two failures are DT-1 (ACT-0986) and F1-b, the ACT-1002 guard.
    Both fail for their recorded reasons.
  - The log is `.local/s122-act1001-final-qa-fullsuite.log`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **F1-b is separate intake, ACT-1002** (fixed in `63605970`; retired
  2026-09-30).
  - `instantiate_ctor` re-resolves the type by its bare spelling, and no
    S122 hunk touches that chain.
  - The bare pattern fails identically.
  - The cell stays RED and unignored as that defect's guard.
  - Its failure moved from the parent ambiguity to `instantiate_ctor`,
    which shows the core leg works. The core cell asserts that directly.
- **Core cell limit.** Its RED rests on F1-b's recorded pre-fix observation
  at the same call. It will not be run against the pre-fix tree.
- **Retained unchanged.**
  - P-2 stays asserted-with-a-named-falsifier.
  - P-3 (`error-swallow`) waits on the user's fix-or-defer ruling.
  - F5 and review A2 remain residuals with named falsifiers.

### ACT-1001 final handoffs completed — 2026-09-28

- QA's exact H1 pattern-head cell passes. The paired ACT-1002 full
  pattern-check module cell remains RED with `unknown type in constructor: test/Qtok`.
  Focused result: one pass, one expected failure. The existing pre-fix
  ambiguity observation supplies H1's detection evidence, as allocated.
- H2 fixed stamp and H3 coverage bands are applied. No production code
  changed after the final 6251-test run; no further suite or review cycle
  is required by the QA handoff. P-1 and F1/F3 are accepted.

### ACT-1002 fix readiness — evidence allocation (2026-09-28)

The user ruled fix. `design` (`cranelisp-typecheck`) owns the correction's
shape; this allocation names conditions and does not presume that shape. No
inter-crate public-API, `cranelisp-types` or `.meta.json` change is expected;
if the shape needs one, the wave stops for `arch` and the user.

**Condition (acceptance, spec §8.5.2 with §8.6.4).** When a type and another
type's constructor share a spelling, a match on that type's constructors
typechecks and runs: dotted and bare heads, data and nullary constructors,
and exhaustiveness without a wildcard. The contesting constructor keeps its
own pattern meaning.

**Measured versus predicted.**

- Measured: the rejection is raised in `infer.rs::instantiate_ctor`, the only
  producer of `unknown type in constructor`. The dotted guard and the bare
  probe (`.local/s122-act1001-f1-dev/probe-bare-pattern.log`) both hit it. The <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  guard's control shows `Qtok` has the candidates `test/Qtok` and
  `test/Qwrap.Qtok`. The call `(Qa 1)` typechecks as `test/Qtok`; it has not
  been executed.
- Source-predicted only: `lookup_type_def_in_module` → `read_view` →
  `resolve_entry_in_module` → `resolve_terminal_entry_and_home` →
  `scope_resolve_in(..).ok()` turns the contested spelling's `Ambiguous` into
  `None`. The attribution stays provisional until M0 below.
- Falsifier: under the contest the type-def read returns the type while the
  pattern still fails, or the uncontested sibling also returns `None`.

**Reader census (source-read; unmeasured unless allocated).**

| Reader | Predicted face under the contest | Allocation |
|---|---|---|
| `infer.rs::instantiate_ctor` | The observed rejection, for pattern heads and synthesized constructor bodies | M1, M2 |
| `infer.rs` match covered-ctor projection | Drops covered constructors | M3 |
| `crates/cranelisp-typecheck/src/adt.rs::check_exhaustiveness_in_module` | `unknown type in match` without a wildcard | M3 |
| `infer.rs::check_constructor_pattern` scrutinee-directed head gate (`scope_resolve` on the type name) | A contested bare pattern loses scrutinee-directed resolution | M4, if `design` includes it; otherwise a residual with this falsifier |
| typecheck's module-scope internal-constructor gate (deleted in S125 W5) | Fails open | None: `is_internal_constructor_check_with_state` reads `internal` off the terminal constructor |
| `checker.rs::fqtn_for_type` | — | None: test-only |
| `builtins.rs` bootstrap reads of `SList`, `Sexp`, `IO` | — | None: user code cannot register into `macros` or `primitives` |
| Backend `context.rs::lookup_type_def` | — | Raw FQ-keyed probe; the bare projection is a candidate, not a binding. Composition is observed by T1 |

**The guard.** `crates/cranelisp-typecheck/src/infer/tests.rs::dotted_pattern_under_type_parent_contested_by_constructor_resolves`
stays the acceptance cell (module) for the dotted data head. It is RED for
the intended reason and its control prevents a vacuous GREEN. Limits: its
wildcard arm short-circuits exhaustiveness, and it observes typecheck only.

**Module evidence (`dev`, `cranelisp-typecheck`, each RED before the fix).**

- **M0, mechanism at its seam.** Before the fix, observe the type-def read
  that `instantiate_ctor` uses: `None` in the contested world and the type in
  a sibling world without `Qwrap`. If the fix changes that shared reader,
  commit this as a reader cell; otherwise a logged probe suffices. A result
  matching the falsifier stops the fix and returns to `qa`.
- **M1.** The guard goes GREEN unchanged.
- **M2, bare head.** `(Qa n)` in the same world. It is RED with the recorded
  message before the fix.
- **M3, exhaustiveness.** Positive: `Qtok.Qa` and `Qtok.Qb` arms with no
  wildcard are accepted. Negative: the `Qtok.Qa` arm alone is rejected as
  non-exhaustive, naming `Qb`, not as an unknown type. It discriminates a
  correction confined to `instantiate_ctor`, which the guard cannot.
- **M4, conditional.** Only if `design` brings the scrutinee-directed head
  gate into scope: a bare pattern contested by another type's constructor,
  against a determined `Qtok` scrutinee.
- Keep the H1 core cell and the existing pattern and exhaustiveness cells
  GREEN as over-correction fences.

**Independent evidence (`test`, one e2e cell, required).**

- **T1, acceptance, §8.5.2 with §8.6.4.** A program in the ACT-1002 world
  constructs and matches both types with dotted and bare heads, a nullary
  arm, no wildcard, and a `Qwrap.Qtok` pattern, asserting its exact value in
  every mode. It is RED before the fix with a rejection naming
  `unknown type in constructor`, not an unrelated parse or setup error.
- **Residual it covers.** No program in this world has been executed. The
  backend match lowering and layout for a type whose name is contested are
  only source-read, and the user-visible face is a rejected conforming
  program. Module cells cannot observe either. One cell costs seconds.
- **Optional fence.** Probe the bare contesting pattern `(Qtok x)` against a
  `Qwrap` scrutinee once before the fix. If it passes, keep it in T1 as a
  fence against a correction that lets the type win the spelling. If it
  fails, leave it out and file intake to `qa`.

**Gates for ACT-1002 acceptance.**

1. T1 and M2–M3 (and M4 if in scope) observed RED before the fix; M0
   recorded.
2. `dev`'s release gate for `cranelisp-typecheck` (METHOD §2.3).
3. Focused runs: every M cell, the guard, H1, and the `spec_06_pattern_matching`
   and `spec_08_modules` binaries.
4. One full `cargo nextest run --no-fail-fast` after the fix and before the
   `--test` harness work, because the touched readers serve every match.
   The only expected RED is DT-1.
5. A finding-scoped `review` of the typecheck change, then `qa` final
   adequacy and the §8.5.2 band update, with the document checks.

### ACT-1002 final adequacy (2026-09-28)

**Verdict: adequate.** Every allocated condition was observed RED for the
intended reason and then GREEN. The finding-scoped `review`
(`.local/s122-act1002-review-result.md`) found no blocking or required <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
finding. Its three advisory findings are classified below; none changes an
observable or reopens a condition.

| Condition | Evidence | Class | Judgment |
|---|---|---|---|
| M0: the mechanism at its seam | `.local/s122-act1002-dev/m0-seam-probe.log`. In the contested world, `scope_resolve_in(test, Qtok)` is `Ambiguous` over `test/Qtok` and `test/Qwrap.Qtok`, and `lookup_type_def_in_module` is `None`, while the keyed probe returns `[Qa, Qb]`. The sibling world returns the type both ways. The falsifier was not observed | Diagnostic (attribution) | Attribution confirmed; no longer provisional | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| M1: the dotted data head | The guard `crates/cranelisp-typecheck/src/infer/tests.rs::dotted_pattern_under_type_parent_contested_by_constructor_resolves` is unchanged apart from its stamp. It was RED with `unknown type in constructor: test/Qtok`, then GREEN | Acceptance (module) | Adequate |
| M2: the bare data head | `crates/cranelisp-typecheck/src/infer/tests.rs::bare_pattern_under_type_contested_by_constructor_resolves`: RED with the same message, then GREEN | Acceptance (module) | Adequate |
| M3: exhaustiveness without a wildcard, both legs | `crates/cranelisp-typecheck/src/infer/tests.rs::exhaustiveness_under_type_contested_by_constructor_reads_the_type`. The staged fix discriminates each reader: with `instantiate_ctor` alone the cell stays RED with `unknown type in match: Qtok`; with exhaustiveness added it stays RED with `missing constructor(s) Qa, Qb`, because the projection is unfixed. The negative asserts `ends_with("missing constructor(s) Qb")` | Acceptance (module) | Adequate |
| The identity reader | `crates/cranelisp-typecheck/src/checker/tests.rs::type_def_by_identity_reads_the_key_under_a_contested_spelling` covers a sum, a product facet, candidate controls, and a constructor key that returns `None` | Module evidence for a new function (no RED possible) | Adequate |
| T1: composition in every mode | `tests/spec_06_pattern_matching.rs::type_named_like_other_types_ctor_matches_its_own_ctors`, unchanged. It was RED in all six permutations with `unknown type in constructor: user/Qtok`. It is now GREEN with exactly `63` in the focused run and in the full suite. Its `32` term fences the contesting constructor's own pattern | Acceptance | Adequate |
| Over-correction fences | H1 `…_resolves_at_core`, the `dotted_member_…_contested_by_constructor_resolves` pair, `same_named_ctors_dotted_*`, and the `spec_06_pattern_matching` and `spec_08_modules` binaries (158/158) | Safety fence | GREEN |

- **Gates.**
  - `cranelisp-typecheck` check, check-tests and crate nextest (972/972) pass.
  - Clippy reports 190 warnings, none in a changed hunk.
  - `check_documents.py` reports 0 findings; `spec_link_check.py` reports
    none mis-cited or malformed.
- **Clippy limit.** The pre-change clippy count was inferred rather than
  measured. The two lints near the change anchor on signatures the change did
  not touch. This does not change the judgment.
- **Full suite (one run).** The count is 6256 run, 6255 passed, and one
  failure: DT-1 (ACT-0986 carry), as expected. The one skip is the ignored
  benchmark. Log: `.local/s122-act1002-dev/full-suite.log`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Count reconciliation.** 6251 + 5 = 6256:
  - The 6251-test run predates the ACT-1001 H1 core cell. Its focused log
    (`.local/s122-act1001-final-h1.log`) shows 969 crate tests. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - `dev`'s crate gate shows 972 = 969 + M2 + M3 + the reader cell.
  - T1 is the fifth test.
- **Not allocated.**
  - A reverse-declaration-order cell. The keyed read takes no
    declaration-order input, so the order independence is structural.
  - A second layer for the contesting constructor. T1's `32` term already
    observes it.

**Residuals that stay after ACT-1002 retires.** Each has a standing record
and a trigger.

- **The scrutinee-in-scope gate of `check_constructor_pattern`** (M4, excluded
  by `design`) and the bare type positions. They are recorded in
  `design/typecheck/typecheck.md` §11, "Some bare type positions do not filter
  to type candidates"; the trigger is a failing cell.
  - Falsifier for the gate: a bare pattern whose constructor spelling is
    shared by two types, matched against a determined `Qtok` scrutinee in the
    ACT-1002 world, is rejected as ambiguous or resolves to the other type.
- **The warm-REPL deftype echo** omits `; match:` for the contested type. This
  is new intake,
  ACT-1003 (closed S125).
  It is outside the pattern readers this correction covers, and it neither
  blocks nor reopens ACT-1002.

**Review findings — classification.**

| Finding | Class | Owner and disposition |
|---|---|---|
| A1: in `check_exhaustiveness_in_module`, the `internal`-flag fallback for a product constructor still scope-resolves the constructor's spelling | Residual. It is correct today: a contested spelling yields `internal = false`, and the only internal constructor (`IO`'s `Bind`) hits its canonical key | `design` records it in `typecheck.md` §11 with the falsifier: a user-unconstructable `internal: true` product constructor whose spelling is contested. Or `dev` converges it on the raw key probe `instantiate_ctor` uses. If `dev` converges it, the evidence is the crate lib tier plus focused runs of the M cells, T1 and the two binaries. No full suite and no re-review are needed unless more than that one call changes |
| A2: stale commentary at `infer.rs` (Principle 17 narration), the `check_exhaustiveness_in_module` rustdoc and `ModuleReadView::lookup_type_def` | Commentary. It does not bear on evidence | `dev`, comment-only, before commit. Gate: `cargo fmt --check` and `cargo check -p cranelisp-typecheck` |
| A2, pre-existing: the rustdocs of `resolve_entry_in_module`, `resolve_terminal_entry_and_home` and `_scoped` describe a raw chain-follow over a body that is `scope_resolve_in` | Maintenance: a stale record that made the ACT-1002 path read as keyed. It is not a product defect and not ACT-1002 evidence | `dev` (`cranelisp-typecheck`), comment-only. Take it in the A2 pass if `sprint` admits it; otherwise `sprint` files an action to `dev` |
| A3: the §3.3 rule "a reader holding an `FQTypeName` reads by key" is graded by inspection only | Assurance grade | `design` states it as asserted-with-a-named-falsifier: a production caller passes an `FQTypeName`'s halves to `lookup_type_def_in_module` or a scope reader. Review's census found none. Once the §11 internal-constructor convergence retires the last production caller, restricting that reader to tests makes the rule structural |
| Outstanding dev-report items 1–5 | Evidence currency | Discharged by `.local/s122-act1002-dev-result.md` and the count reconciliation above. The only limit is the clippy baseline, as stated | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**If a correction follows.** Converging A1 is the only candidate that changes
production code, and its re-check is stated in its row. `qa` reassesses only
if a change alters a message, a reader's scope or T1's condition.

## Shared test runner and `--test` — evidence delta (2026-09-28)

**Authority.** [CLI §0.2.2](../../repl/spec/00-cli-invocation.md#022-test-mode---test-s122);
[§16.1, §16.2 and §16.6](../../repl/spec/16-test-discovery.md);
[`design/int/test-runner.md`](../../design/int/test-runner.md); the approved
`run_tests`/`TestRunReport` delta; and the 2026-09-28 rulings in
[SPRINT](../../sprints/archive/sprint-122.md). `/run-tests`, `/run-all-tests` and `--test`
are one runner. They differ only in selection and in what the host does with
the report. No condition below treats a shared behaviour as mode policy.
ACT-0988 keeps configurable selection and failure diagnostics.

**Supersedes the DT-1 carry.** DT-1 expected discovery under `--run`, which
§16.6 now forbids. TR-5 replaces it with the `--run` refusal. Gate 5 below
replaces the earlier band conditions that waited on DT-1 (Appendix A and REPL
§16.3). DT-1's cell is deleted.

### Independent evidence (`test`)

All cells are end to end. Each is acceptance evidence for the section named in
its row unless the row says otherwise. A cell is written and observed RED
before `dev` starts, and the RED is observed for the stated reason.

| Cell | Condition | Wrong outcome it discriminates | Pre-change RED |
|---|---|---|---|
| TR-1 execution and parity (§16.1, §16.2, §0.2.2 report, exit, warnings) | The project has no `main` and one `user.cl` with exact-typed tests in this order: pass, `(Some "boom")`, a `div-i64` panic, pass. It also has: <br>• `(defn test-e [] None)`, which typecheck pins to exactly `(Fn [] (Option String))` ([monomorphisation §3.2](../../design/typecheck/monomorphisation.md#32-roots)), so it is an eligible, passing test; <br>• the mistyped `(defn test-f [] (Some 1))`, whose scheme is `(Fn [] (Option Int))`. <br>Under `--test`: <br>• exit 1; <br>• stdout has five FQ result lines in order (`ok`, `FAILED: boom`, `PANIC: …division by zero…`, `ok`, `ok`) and the summary `3 passed, 2 failed`; <br>• `test-f` has no result line, and stderr warns naming its FQ name. <br>REPL `/run-tests` on the same file shows the same result lines and summary with the timing masked, excludes `test-f` and shows the warning | A run that stops at the first failure or panic; bare names; a scan that checks the prefix or only the `Option` head and so runs `test-f`; an eligibility read that misses the pinned scheme and excludes `test-e`; a warning on no stream; a separate CLI report builder; a required `main` | Unknown flag with no report. The `test-f` leg has no pre-change e2e RED; its exclusion was observed RED at discovery row 2 (`user/test-int … ok` was run) |
| TR-2 `main` (§0.2.2) | TR-3's entry defines `(defn main [] (div-i64 1 0))`. The run exits 0 with a report. Stderr names neither `main` nor `division by zero` | `validate_main` applied; `main` called | Unknown flag |
| TR-3 chain selection (§0.2.2), fresh and cached | The report's name set is exact. Admitted: <br>• the entry; <br>• an `import` target; <br>• a module that target `export`s; <br>• an unimported `(mod- …)` child of the entry; <br>• a `(mod …)` child of the exported module; <br>• a project-root `prelude.cl`. <br>Each of these is absent even though it has a test: <br>• an alias-only import; <br>• a null import; <br>• a module loaded only by FQ reference. <br>`run_again()` gives the same set. `test` confirms that the second run restores from the cache, and states how | Selection by loaded modules; alias-only, null or FQ edges; missing child edges; `file_path` unrecorded in batch mode (fresh leg); child or edge tables missing after restore (cached leg; FIXME 0868 face) | Unknown flag |
| TR-4 library stop (§0.2.2, §16.2.2) | `.lib_dir("lib")`, a lib directory inside the project. The entry imports lib module `L`. `L` has a test, declares a child with a test, and imports project module `p`, which has a test. <br>• `--test` reports only the entry's tests. <br>• A second project with `lib/prelude.cl` and no root prelude contributes no prelude test. <br>• REPL `/run-all-tests` after loading `L` includes `p` and the user module's tests and excludes `L` and its child | Walking through a library; the path-prefix classifier; a library prelude as an edge | `--test`: unknown flag. `/run-all-tests`: `L`'s tests listed (prefix classifier) |
| TR-5 refusal (§16.6, §0.2.1 parity; replaces DT-1) | A program has an uncalled `helper` that calls `discover-tests`, a bare import, `main` returning `(Pure 7)` and one test. <br>• `--run`, `--link` and `--test` each exit 1 before running anything. <br>• Stderr names `discover-tests` and the referencing function, and names the REPL and `--test`. <br>• The diagnostic line is identical in all three modes (design §7.3; the user's same-code ruling). <br>• `--link` writes no artifact; `--test` prints no result line or summary. <br>Import-only control: without `helper`, `--run` exits 7 and `--test` exits 0 with a report | Refusal missing in one mode; a refusal only after execution; per-mode text; an import treated as a reference | `--run` exits 7. The `--link` remedy offers `--run`. `--test` is an unknown flag |
| TR-5c cached refusal | `h` defines the `discover-tests` helper and a pure `label`. A REPL session warms `h`'s cache; then `--run` on an entry that imports `h`'s `label` is still refused with TR-5's diagnostic. Exit 1 alone does not discriminate | The detector does not see bodies restored from the cache (design §9 falsifier) | Observed: exit 1 through a codegen `unresolved symbol: discover-tests`, not the §16.6 diagnostic |
| TR-6 process conventions (§0.2.2, §0.2.1.1, §0.5.5) | `--test` with `--run`, with `--link`, or with `-o`: exit 1, `usage:` on stderr, no report. A missing entry file: exit 1, stderr error, and stdout lacks `No tests found`. A type error in the entry: non-zero exit, no report. A project with no tests: stdout `No tests found`, exit 0 | A missing file treated as an empty run; the combination runs one mode; an empty run exits 1 | Empty run, and the missing-entry leg: the unknown-flag error does not name the file, which §0.5.5 rule 2 requires. The combination and compile-error legs are green before the change because an unknown flag also exits 1, so they are fences once `--test` exists |

- **TR-5c is constructed.** The warm run is shown by
  `module-trace: cache hit (.meta valid) for h`, so the design §9 falsifier is
  observed rather than asserted.
- **Pre-change `--run` divergence.** Fresh `--run` resolved the extern to the
  empty fallback and exited with `main`'s code; cached `--run` failed in
  codegen. The §16.6 refusal replaces both, and TR-5 with TR-5c guards each
  path. No further cell or filing is needed.
- **Maintenance (`test`, same visit).** Each change keeps the test's purpose:
  - `spec_12_runtime.rs::run_tests_empty_module_reports_no_tests` expects
    `No tests found`. It is RED before the change.
  - The `(defn test-… [] None)` fixtures became exact-typed. The change was
    not required, because typecheck pins that shape to the exact scheme. They
    remain valid and keep their subjects. TR-1's `test-e` carries the pinned
    shape end to end:
    - in `spec_12_runtime.rs`: `run_tests_reports_passes`,
      `run_tests_multiple_passes_count`, `run_tests_mixed_pass_and_fail_counts`
      and `run_tests_neg_ignores_non_test_prefixed_fns`;
    - in `regression.rs`: `TRIVIAL_MOD` and `TWO_TRIVIAL_MOD`.
  - SG-1 (`stdlib_conformance::stdlib_all_public_modules_compile_and_run`) is
    a safety fence against compiler regressions that break stdlib compilation.
    Under §16.6 a public module whose compiled functions reference
    `discover-tests` cannot run under `--run`. Today these are `testing.runner`
    and its declaring parent `testing`. The fence therefore:
    - names that set explicitly, citing §16.6, so a reference spreading into
      another module fails the fence;
    - requires each named module's `--run` to fail with the §16.6 refusal
      (the output names `discover-tests` in the refusal wording), and not with
      any other error. `--run` waits for compilation before the refusal runs,
      so the refusal still shows that the module compiled;
    - fails if a named module exits 0;
    - keeps exit 0 for every other public module.

    The ordering is source-read: `main.rs` runs `wait_inmem_complete()?`
    before `trampoline` reaches `refuse_dev_session_externs`. It is refuted if
    a named module containing a type error is reported with the §16.6 text.
  - `regression.rs::wave6_run_tests_batched_html_completes_without_crash`
    matches `No tests found`.
  - `link.rs::link_module_referencing_discover_tests_extern_fails_with_friendly_message`
    takes the new remedy tokens, or folds into TR-5.
  - `discover_tests_named_module_under_run_counts_its_tests` is deleted along
    with its `// defect:` line.
  - The existing REPL `discover-tests` cells stay as they are.
- **Harness.** Invoke `--test` through a new mode builder or
  `.repl().cli_flag(…)`; `test` chooses.
- **Observation limit.** The report must be on stdout. Nothing in the spec says
  stdout carries only the report, so assert the lines' presence and order, not
  exclusivity.

### Module evidence (`dev`, Binary/int)

- Implement the unit-test design rows of [the runner design](../../design/int/test-runner.md#10-unit-test-design) as written. These rows
  must be observed RED before the change:
  - run 2 (the failing value is released);
  - run 7 (the empty text);
  - refusal 1 (the one diagnostic);
  - selection 2 (the library stop);
  - selection 8 (`file_path` is recorded with introspection off);
  - discovery 2 (the exact scheme);
  - the `main.rs` rows.

  Rows on new seams arrive green; say so in the report.
- **Extend** `main.rs::tests::target_before_or_after_mode_flag_parses_identically`
  (or add a sibling test). `--test` must parse the target, worker flags,
  `--no-cache` and the agent flags exactly as `--run` does. §0.2.2 settles
  these conventions and the design's row 1 does not cover them.
- The run 2 row is the only evidence for the failing-value release. It needs no
  end-to-end cell.

### Gates

1. The `test` cells and the maintenance changes land. The TR-1, TR-3, TR-4,
   TR-5 and empty-run REDs are logged with their reasons, before any
   production edit.
2. `dev` implements the change and logs each module RED before its GREEN. The
   release gate is METHOD §2.3 for `cranelisp`.
3. Focused runs:
   - the TR cells;
   - the edited binaries: `spec_12_runtime`, `link`, `regression` and
     `cache`;
   - `tests/cache.rs::cache_restored_parent_enrols_private_test_child`.
4. One full `cargo nextest run --no-fail-fast`. The expected result is no
   failures and one skip (the ignored benchmark). ACT-1002's T1 and module
   cells must remain green. Any failure that does not trace to an open filing
   is a regression.
5. `review` runs, and the public `pub` diff goes to the user. `qa` then makes
   the final adequacy judgment and restores these coverage bands: §0.2.2,
   §16.1, §16.2 and its subsections, §16.6, the `-o` row of §0.2.1.1, and the
   Appendix A `discover-tests` row.

### Leads — classification

| Lead | Judgment |
|---|---|
| A failing test's value is never released | Real by source read. `dev` run row 2 covers it |
| `--test` needs the runner state installed | Retired. The refusal ruling makes it unreachable, and TR-5 observes that |
| FIXME 0868: cache and fresh parity | The existing REPL cell is reused. TR-3's cached leg covers the `--test` walk. The FIXME's disposition belongs to its target role |
| `/run-all-tests` prefix classification | The TR-4 REPL leg is the predicted RED |
| In-language discovery has no warning channel; the wrapper reads a null slot as `None`; in-language failure values follow language RC | Outside the host runner. The first is ACT-0986 scope and the others are REPL-only residuals. None is allocated |
| Declared-child file resolution diverges from §8.2.5 | Selection is unaffected because a child takes its parent's class (selection row 3). Retained as modules intake. Falsifier: a missing child of a project parent resolves from a lib directory instead of failing |
| The detector matches bare spellings | Over-refusal, now extended to `--run`. It is not reproduced and is unlikely. Falsifier: a module that defines `discover-tests` and calls it bare is refused under `--run`. Not allocated |
| A macro clause that calls `discover-tests` runs before the refusal | Unreproduced and was already true under `--link`. Falsifier: a batch compile whose macro expansion calls the primitive exits other than through the refusal. Not allocated |

**Readiness: ready for `test`, then `dev`.** No blocker. All cells are
constructible with the existing harness (`lib_dir`, `prelude.cl`, `run_again`,
`cli_flag`).

### Shared test runner — final adequacy (2026-09-28)

**Basis.**

- Source: `0272a5d9` plus the dirty tree.
- Full run: 6298 run, 6298 passed, 1 skipped (the ignored `concurrency_spark`
  benchmark), in `.local/s122-r1-dev-full.log`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- Currency: no file under `src/`, `crates/`, `tests/` or `stdlib/` is newer
  than that log.
- Documents: the checker reports 514 documents and 0 findings.

**Judgment: adequate.** Every allocated condition has green, discriminating
evidence, with the limits below. The runner's product acceptance is the
user's, together with the pending public-diff confirmation.

| Condition | Evidence | Class | Judgment |
|---|---|---|---|
| TR-1 to TR-6 and TR-5c | Green in the full run. Pre-change REDs were logged by `test`. TR-1 and SG-1 were corrected as evidence premises (`test-e` is pinned and admitted; the §16.6 set is refused) | Acceptance | Adequate. `test-f` has no end-to-end RED; its unit RED is discovery row 2 |
| `/tests-for` uses the shared predicate (review R-1) | `src/repl/commands.rs::tests_for_filter_tests::tests_for_lists_only_referers_with_the_test_signature` was observed RED (it listed the mistyped `test-bad`) and then GREEN. Its siblings differ only in scheme. The e2e fixture `tests/agent.rs::tests_for_filters_to_test_functions` is exact-typed and asserts its own premise. The scoped re-review resolved R-1 | Acceptance (module) | Adequate. The "one scan" claim is again asserted with its design §9 falsifier, which a grep confirms is not tripped |
| Design §10 module rows and the parse-parity cell | Present (review §3). Run row 2 was observed RED at 4 allocated and 2 released | Acceptance (module) | Adequate |
| SG-1 | Both named modules were observed exiting 1 with the §16.6 text | Safety fence | Adequate |
| Documentation example | `.local/s122-test-runner-acceptance.log`. The `user/cli-reference.md` `test-add` example under the stdlib prelude exits 0 when passing, 1 when failing and 0 when empty. The smoke binary's sha matches the current `target/debug/cranelisp` | Maintenance check (documentation currency) | Current | <!-- doc-check: literal reason="Session-local log and build output paths named on purpose; not retained" -->

**Bands restored:**

- CLI §0 mode table, §0.2.2 (each clause), the `-o` row of §0.2.1.1, and the
  `--test` leg of §0.5.5 rule 2;
- REPL §16.1, §16.2, §16.2.1, §16.2.2 and §16.6;
- REPL §17.6.2's test-function definition;
- the Appendix A `discover-tests` row.

Heading tags keep their `[S122]`/`[R4]` text because they form the inbound
anchors. The paragraph annotations govern. §16.3 stays partial, because
freshness, the union and absence without an import are unevidenced.

**Accepted gate deviation.** METHOD §2.3 gate 4 (zero new lints) for
`cranelisp` admits exactly the 23 `result_large_err` instances the review
counted:

- `run.rs` 12, `selection.rs` 4, `session_tests.rs` 3, `result_owner.rs` 2 and
  `commands.rs` 2;
- the total goes from 785 to 804, with two `question_mark` and two
  `unneeded_struct_pattern` instances removed;
- no other lint kind was added.

They follow from the approved `Result<_, CranelispError>` signature. The R-1
correction added none. This admits no suppression, no other lint and no
crate-wide policy.

**Residuals.** None is allocated. Each has a named falsifier or owner:

- In-language `discover-tests` excludes without a warning: ACT-0986 item 1.
- `--run` and `--link` do not name a missing entry file: ACT-1004.
- The REPL leg of the `-o` rejection has no evidence. The `--run` and `--test`
  legs exercise the same `select_action` check. Falsifier: `cranelisp -o x`
  starts a REPL.
- The §16.2 Tracing bullet has no evidence. Falsifier: `/run-tests` prints a
  trace for a failing test.
- A panic-only exit status and `--test` flag parsing are unit-pinned only.
- The cross-module union order is unspecified by §16.3 (review R-4).
  Falsifier: a spec ruling that fixes it.
- Design §12 leads (macro-clause execution, bare-spelling over-refusal, REPL
  cache-hit parity) stay classified as in the leads table above.
- SG-1's named set can only become vacuous by a module leaving the public
  enumeration, which also leaves the fence's scope. A renamed module falls to
  the exit-0 condition and fails. §16.6 acceptance rests on TR-5, so a
  membership assertion earns no residual.
- The `tests/agent.rs` premise assertion was not observed failing. By
  construction it cannot match the old `(Fn [] primitives/Int)` echo. It is a
  maintenance check on the fixture.
- The remedy phrasing is matched by substring against its single source.

## Persistence reproduced failures — attribution and readiness (2026-09-28)

> **Superseded for P1.** The [restart boundary delta](#restart-boundary-for-structural-type-changes--evidence-delta-2026-09-29)
> replaces the P1 row, PR-1, PR-3's field-count leg, PR-4, the P1 boundary
> decision and the P1 `// defect:` handoff below. PR-2, PR-5 and PR-6 stand.

**Basis.** `0272a5d9` plus the working tree. `test` added seven cells to
`tests/repl_persist.rs` (sha256 `8afa25e8…6c5b`): four RED and three GREEN.
The persistence binary gave 46 passed and 4 failed; the 43 earlier cells pass
(`.local/s122-persistence-residual-test-result.md`, logs alongside). The <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
6298-pass full run predates these cells. QA read the cited source and ran
nothing. The user deferred ACT-1005 and directed fixing these failures now.
Every RED, control and new condition below is acceptance evidence for its
cited requirement.

### Attribution

| RED | Mechanism | Discriminating control | Refuter | Class | Where it entered |
|---|---|---|---|---|---|
| P1 `persist_external_edit_adding_product_field_reloads` | **Provisional.** `reload_module` keeps the prior bindings, and publication checks each constructor against its prior binding ([session transaction §7.3](../../design/int/session-transaction.md#73-the-watcher-and-reload-path)). `same_publishable_origin` treats a constructor's `field_count` as part of its origin identity. Not observed: whether `validate_publication_collision` or `unpublished_synthesized_replacement_target` raises | A changed field type keeps the count and reloads. An added sum constructor reloads. The refusal does not depend on earlier turns or on how `T` was installed | A sum constructor whose payload arity changes reloads | `wrong-reject` | Int reload design. §7.3 checks a reload against the prior bindings, although §14.2 step 2 starts it from cleared state. No watcher cell reloaded a `deftype` |
| P3 typecheck and commit-gate cells | **Confirmed in source.** In pass 2, `process_regular_form_with_origin` writes the record's `sexp`, `expanded` and `ast` before the cluster typecheck and commit gate. It writes `source` only when absent, so the prior text stays. A rejection restores nothing. The old text no longer re-parses to the new `sexp`, so regeneration renders the rejected `sexp`. That matches the observed file | `rejected_change_does_not_write_an_incoherent_backing_file`: rejection with no later regeneration leaves the file coherent. `persist_function_replacement_persists_through_restart`: an accepted replacement persists | With the writer still before typecheck, a rejected redefinition followed by regeneration writes the prior form | `partial-record-update`, widened (`tests/AGENTS.md`) | Int design [§2.4.1](../../design/int/session-persistence.md#241-who-writes-a-record) row 1 places the writer in form processing, and §2.4.4 recorded the limit as unconfirmed. The rejection cell ended before any later regeneration |
| P4 `persist_mod_turn_on_cache_restored_macro_expanded_module` | **Confirmed in source.** Rehydration (`save::authored_keys`) keys only native definition heads and `begin` members. A top-level macro call gets no key, so `x-def` has no record, and §2.4.3 refuses the write. The entry module is rebuilt from source over its preloaded table, so form processing writes its records. That is why the entry face did not reproduce | The same turn in the session that compiled `lib` from source regenerates `lib.cl`. The no-macro probe p4g also regenerates | A restored `lib` without a macro call also refuses; p4g did not | `enumeration-miss` | Int design's former §2.4.4 first limit, now carried by [§2.4.5](../../design/int/session-persistence.md#245-editing-a-cache-installed-module). Its trigger, a QA-confirmed reproduction, is now met. No cell regenerated a macro-expanded module restored from cache |

### Requirement support

- **P1.** §14.2 steps 2–3 and §15.3 require an external edit to be
  recompiled. §18's introduction, §18.5 and §15.6 name reload or restart as
  the route for a structural change that live redefinition rejects.
- **P3.** §15.6 and §18.8 state it directly.
- **P4.** §15.1 names only the entry module, which is the caveat `test`
  raised. QA finds the requirement supported without a new ruling:
  - §3.9 calls a `/mod M` defining turn the file-backed dev loop that
    "edit[s] a module in place".
  - §3.9 also requires fresh and cache-restored `/mod M` turns to be
    indistinguishable to the user.
  - §15.4 rule 6 makes round trip independent of cache restore.
  - Design §1.1 regenerates the current module, and the fresh control
    exercises that path. Under an entry-only reading, the two install paths
    would still diverge.
  - Clarifying §15.1's scope is advisory for `spec`. Falsifier: a user ruling
    that a non-entry `/mod` turn is not persisted. The file assertion would
    then give way to a parity assertion.

### Evidence delta

`design`(int) settles each mechanism first. `dev`(src) then realizes it with
module evidence, and `test` adds the independent cells below. Write each new
RED first (METHOD §2.2).

| ID | Condition | Plausible wrong outcome | Layer and owner | Existing evidence |
|---|---|---|---|---|
| PR-1 | A reload that changes a product type's field count, up or down, reports `[updated: …]`, and the new constructor and accessors return the new layout's values | The refusal persists, or the reload succeeds but reads the old layout | The P1 RED. `dev`: a unit at the reload publication seam covering both directions, with the prior slot retained rather than zeroed (§7.3) | P1 RED and two controls |
| PR-2 | A live REPL `deftype` redefinition that changes the field count is still rejected atomically. The prior type stays live and the backing file is unchanged (§18.5, §15.6) | The fix relaxes constructor identity for every publication, so a live redefinition reinterprets values under a changed layout | `test`: a new e2e twin of PR-1. Types-crate units pin the origin refusals, for example `unpublished_synthesized_replacement_refuses_wrong_origin_and_shape_atomically` | No e2e cell covers §18.5 |
| PR-3 (P5) | After a successful reload that changes a declaration, the next regeneration writes the edited declaration, and a cold restart yields it | A stale rehydrated or REPL-text record overwrites the edit (design §2.4.4, second limit) | `test`: new e2e cells on two routes. A field-type change is reachable today; commit it as a RED if it fails. A field-count change becomes reachable with PR-1 | None |
| PR-4 | An importing dependent that uses the changed type is re-typechecked and recompiled. It returns the new layout's value, or `[errors: …]` for source that is now ill-typed. It never runs code compiled for the old layout | The dependent keeps old-layout code; the result is type confusion, not only staleness | `test`: one new e2e cell. `watch_cascade_invalidates_dependent_module_on_dep_change` accepts `[errors:]` and reads no value | Notification only |
| PR-5 | A rejected function redefinition, at typecheck or at the commit gate, leaves every carrier of its record at the prior generation. The next regeneration and a cold restart run the prior definition | Only the text is restored, or only the typecheck path is fixed | The two P3 REDs. `dev`: a writer-seam unit for both rejection stages, a rejected first definition with no prior, and an accepted replacement updating every carrier | P3 REDs and two controls |
| PR-6 | A `/mod` turn in a cache-restored non-entry module whose file has a top-level macro call regenerates that module's backing file. The call appears once, beside the new definition, and a cold restart yields every definition. Entering such a module recompiles it from its backing file through the ordinary reload ([design §2.4.5](../../design/int/session-persistence.md#245-editing-a-cache-installed-module)) | The warning persists; the call is written once per definition it produced; the recompile also fires for the entry or a fresh module; the reload loses the backing path, so regeneration writes a different file; or §2.4.3 stops refusing a genuinely unrenderable entry | The P4 RED, which counts the call and restarts cold. `dev`: units for the recompile trigger, a negative for the entry and fresh targets, backing-path retention across reload, and the retained §2.4.3 refusal | P4 RED and fresh control |

`test` also re-runs the archived P2 probes after the P3 correction. This is a
diagnostic observer and gates nothing (ACT-0998 face 2).

**Gate.** Before `review`, `dev` completes its release gate. QA then judges
adequacy from the four REDs flipping, PR-2 to PR-4, the full persistence
binary and one full `cargo nextest run --no-fail-fast`. The P3/P4/P5 subset is
judged without the full run, which waits for P1 and ACT-1006 (bounded adequacy
below).

### Boundary and API decisions

The evidence requires none. Two design routes would require one:

- **P1.** A change to constructor-origin identity, or a reload-specific
  publication funnel in `cranelisp-types`, changes an invariant `arch` owns
  and types units pin. It goes to `arch` first. Any public-surface delta also
  goes through the inter-crate API user gate. A resolution confined to int
  needs no boundary decision.
- **P4.** Cache-carried attribution changes the `cranelisp-types` serde shape
  and `CACHE_SCHEMA_VERSION` (design §2.4.2). That needs `arch` and the user
  gate. Re-expansion at rehydration stays inside int. If the chosen mechanism
  depends on macro order, `design` states that and routes it through the
  coordinator; ACT-1005 stays deferred.
- **P3** is inside int.

### Handoffs to `test` (comment only)

Replace each cell's `// defect:` line:

- P1:
  `// defect: class=wrong-reject locus=src/session_v4/lifecycle.rs::reload_module found=S122 owner=/dev — provisional: reload publishes over the retained prior bindings, and cranelisp-types same_publishable_origin compares a constructor's field_count`
- Both P3 cells:
  `// defect: class=partial-record-update locus=src/process_form.rs::process_regular_form_with_origin found=S122 owner=/dev — the pass-2 record writer runs before typecheck and the commit gate, and a rejection does not restore the record` <!-- doc-check: literal reason="Defect locus as it stood at S122; 98ea54a0 removed the function" -->
- P4:
  `// defect: class=enumeration-miss locus=src/save.rs (the rehydration keying `authored_keys`, removed in S125) found=S122 owner=/dev — rehydration keys no top-level macro call, so definitions a cached module's macro call produced have no record`

### Limits

- P1's raise site has not been observed. Its sum-arity refuter ran (D1 below)
  and did not fire: the arity change is refused too.

## Persistence P3, P4 and P5 — bounded adequacy (2026-09-28)

**Basis.**

- Source: `0272a5d9` plus the working tree after `dev`(src) visit `df5a3760`
  (`.local/s122-persistence-records-dev-result.md`, logs in <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-persistence-records-dev-scratch/`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- Currency: the final module run (`gate3-lib-final.log`, 914/914) is newer than
  every file under `src/`, `crates/`, `tests/` and `stdlib/`. The final focused
  e2e run (`final-focused-e2e.log`, 233/237) is newer than every changed
  production file. The binary it ran (`d9a1ebd4…2ec1`) predates only the
  `#[cfg(test)]` module `src/session_v4/persistence_tests.rs`.
- The wider 501/505 run (`focused-e2e.log`) predates the last production edits
  (20:54 against 20:55), so it is corroboration, not current evidence.
- No full `cargo nextest run --no-fail-fast` was run. It stays deferred until
  P1 and ACT-1006 are dispositioned, so no whole-suite claim is made.

**Judgment: adequate for P3, P4 and P5 within this basis, subject to two
`dev` repairs before commit** (review F1 and F3 below). `review`
(`.local/s122-persistence-records-review-result.md`) found no blocking finding <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
and independently confirmed:

- publication atomicity;
- the absence of any other ordinary-definition writer;
- keying of every definition kind;
- the reload product replacement and the `/mod` trigger conditions;
- the private boundary.

| Condition | Evidence | Class | Judgment |
|---|---|---|---|
| PR-5 (P3, both rejection stages) | Both P3 e2e cells were observed RED before the fix and GREEN after. Module units for each rejection stage and for an accepted replacement that updates every carrier. A gap drops its staged records structurally: they live in the attempt's own `BuiltProgram` and are dropped on every `Gap` return (review F4). The gap unit does not discriminate that | Acceptance | Adequate |
| PR-3 (P5, field-type routes) | Both field-type cells were observed RED before the fix (`test` `cells-run1.log`) and GREEN after. The module unit covers declaration records replaced by reload and kept by a failed reload | Acceptance | Adequate for the P5 fix. The field-type precondition is now forbidden, so the fence moves to RB-2(b) |
| PR-6 (P4) | The P4 cell was RED before the fix and GREEN after; the fresh control stays GREEN. Module units for the recompile trigger, the entry and fresh-module negatives, and backing-path retention across reload. The unloaded-module leg cannot fail (review F4) | Acceptance | Adequate once F3 is repaired: only these units discriminate the negatives and path retention |
| PR-2 | GREEN before and after | Safety fence (§18.5) | Held |
| PR-4, reorder twin | GREEN before and after | Acceptance (dependent recompile) | Held then; both cells are retired or inverted to RB-5 |
| Module-unit detection | Planted faults M1–M10 each failed the named unit, and every unit passed again on the restored source. The faults were planted against an earlier revision of `persistence_tests.rs`, which changed afterwards (review F3) | Maintenance check (instrument detection) | Adequate for the production units; open for the final persistence units |

**Detection before the fix.** The module units were first observed GREEN on
the fixed code. Faults M1, M5, M6 and M8 each reinstate the pre-fix
behaviour: the pre-publication writer, the product removed on reload, no
`/mod` trigger, and the `insert_cluster` drain.

- M1 and M6 are also covered by e2e REDs observed red-to-green.
- M5 (backing path), M7 (entry exclusion) and M10 (the cache flag) have no
  other discriminating evidence.

**Review findings — classification.**

| Finding | Class | Owner | Effect on adequacy |
|---|---|---|---|
| F1: displaced and stale doc comments | Required code-quality repair | `dev`(src), comment-only, no re-review | Must land before commit; changes no condition |
| F3: the mutation proofs predate the final test file | Weak module witness | `dev`(src): re-arm M5, M7 and M10 against the final `persistence_tests.rs`. M1 and M6 need no re-run | Must land before commit; the PR-6 negatives and path retention rest on it |
| F4: the gap unit's name overclaims, and the unloaded leg is vacuous | Weak module witness | `dev`(src): narrow the name and comment, drop the leg | Advisory; no new cell |
| F2: `insert_cluster` has no effect and its callers' comments say it commits | Design choice | `design`(int) decides retirement, which would make the guard structural; `dev` corrects the four comments | Advisory |
| F5.1 and F5.2: the `/mod` recompile's cost, and its unchecked certification premise | Design question | `design`(int) | Residual below |
| F5.3: `/mod` as a second route into the hang | Intake | `qa`: recorded in ACT-1006 | None |
| Dev residual 4: `/mod` prints on failure and still switches | Spec-silent normative question | Coordinator to `spec` and the user | None |

**Not counted as fixed.** The ACT-1006 hang cell remains RED. The P1 cells,
the PR-4 cells and both PR-3 field-type cells are retired or inverted by the
[restart boundary delta](#restart-boundary-for-structural-type-changes--evidence-delta-2026-09-29).

**Residuals.**

- **Library-directory path on the watcher route.** The unit calls
  `reload_module` with the library path directly. How the watcher derives that
  path is unchanged, and no e2e cell regenerates a library-directory module
  after a watcher reload. Not allocated: the changed code is the product
  replacement the unit discriminates. Falsifier: a watcher reload of
  `libs/m.cl`, a `/mod m` defining turn, then `{root}/m.cl` exists.
- **A `/mod` recompile after the file changed on disk** (review F5.2). If the
  file changed after the cache hit and the watcher has not yet polled, the
  recompile reloads the module alone, without its dependents. A failure there
  is an ACT-1006 route. Whether a later watcher poll still cascades to the
  dependents is unobserved. `design`(int) settles the trigger (F5.1) first;
  then QA allocates.
  - Falsifier: edit a cache-installed library file with no poll in between,
    run `/mod` into it, then call a dependent; the dependent runs the
    pre-edit code.
- **Text on the superseded-residue path.** A dependent recompiled by the
  redefinition-residue transaction would take its rendered form as text. The
  design treats that path as unreachable. Falsifier: a REPL-entered
  dependent's `/source` changes after an ordinary callable redefinition.

**P5 class confirmed.** `partial-record-update` at
`process_regular_form_with_origin`. The writer recorded only functions, so an
accepted reload left the prior declaration record in place. Control: fault M9,
which keys functions only, fails the declaration unit; keying every kind flips
both field-type cells.

**Handoff to `test` (comments only).** Following the convention on the
earlier S122 fixed repros, append `fixed=S122` (with the commit sha at commit)
to the `// defect:` lines of the five flipped cells: both P3 cells, the P4
cell and both PR-3 field-type cells. State each defect in the past tense.

- On the two PR-3 lines, delete `provisional, qa to confirm:`.
- On the P4 line, keep the locus and add prose naming today's route:
  `src/repl/commands.rs::recompile_cache_installed_module` recompiles the
  module from source before the edit.
- Leave the P1, PR-4 field-count and ACT-1006 cells unchanged.

### Diagnostic observers after the correction

**P2, rerun.** `sprint` ran the archived P2 section unchanged against the
fixed binary. Output: `.local/s122-persistence-records-dev-scratch/p2-observed.log`, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
binary `d9a1ebd4…2ec1`. The inputs match the pre-fix cells
(`.local/s122-persistence-residual-test-scratch/probe-run1.log`): <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

| Failed reload, no earlier turn | Edit after the next definition turn: before | After |
|---|---|---|
| p2a: origin refusal (P1) | kept | **lost** |
| p2b: type error | kept | **lost** |
| p2c: parse error | lost | lost |

Every failed reload is now followed by the last published source. This
matched the int design's former §2.4.4 known limits. The module lock in
[§2.4.4](../../design/int/session-persistence.md#244-failed-source) has since
replaced that outcome.
The earlier "kept" outcomes came from records written before any commit
decision (P3) and from declarations that had no record (P5). ACT-0998 face 2
records the classification. The observation selects no policy.

**D1–D7, run.** `sprint` ran the unchanged design script
(`.local/s122-persistence-four-design-scratch/probe-observed.log`, 20:35) <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
against the binary built before the P3/P4 change; the log records no digest.
The reload change (`reload_module` replacing the typecheck product) lies on the
D1–D5 path, so those rows are pre-correction observations. Each needs a
current rerun or a permanent cell before it is relied on.

| Probe | Observed | Classification |
|---|---|---|
| D1 sum payload arity, D2 sum reorder, D3 sum constructor removed, D5 generic product field count | Reload refused with the origin/lifecycle error | Refusal now required by §14.8, but without its restart diagnostic ([restart boundary](#restart-boundary-for-structural-type-changes--evidence-delta-2026-09-29)) |
| D4 `defn` removed from a reloaded file | `[updated:]`, and the removed `h` still returns 2 | New defect intake: [ACT-1007](#act-1007--removed-definition-stays-live-closed) |
| D6 live `deftype` field type changed from `Int` to `String` | Accepted, and the file is rewritten | Defect intake (§18.5 `wrong-accept`), closed: [ACT-1008](#act-1008--live-field-type-change-accepted-closed) |
| D7 live field-count change | Rejected | PR-2 behaviour, already evidenced |

## Restart boundary for structural type changes — evidence delta (2026-09-29)

**Basis.** `0272a5d9` plus the working tree. `tests/repl_persist.rs` sha256
`53dccf27…cb1e`; `tests/repl_watch.rs` `3be88570…1cc6`. QA read the sources
and ran nothing; today's behaviour comes from the recorded runs cited above.

**Authority.**

- REPL [§14.8](../../repl/spec/14-file-watching.md#148-structural-type-changes-require-restart),
  with its mirrors in §15.1, §15.3 and §18.5, under the user's ruling "restart
  is a good resting point for now".
- The route is `arch`'s (`.local/s122-restart-boundary-arch-result.md`). It <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  has no public API delta. The conditions below do not depend on its
  mechanism.

**Supersedes.** This delta supersedes the P1 rows of the
[four-RED readiness](#persistence-reproduced-failures--attribution-and-readiness-2026-09-28):

- the P1 attribution, and its `wrong-reject` class, which §14.8 makes void;
- PR-1;
- PR-3's field-count leg;
- PR-4;
- the P1 boundary decision.

PR-2, PR-5 and PR-6 stand.

**Judgment: ready.** `test` writes the REDs first. `design`(int) and then
`dev` realize the route. Every observable below is reachable through the
binary. Only RB-5 is gated, by ACT-1006.

### Readings adopted

- **"Structural" means §18.5's full identity.** Spec settled this with the
  ruling.
- **A repeated structural save fails again.** §18.5 says that a watcher reload
  does not establish the change. Under §14.8, only a successful reload or a
  restart ends the failure.
- **Diagnostic match.** A cell matches the restart diagnostic on the type's
  name and on `restart`, case-insensitively. If a conforming wording lacks
  that word, return it to QA. Do not steer the product to fit the match.

### Conditions

Every condition is acceptance evidence for its cited section.

| ID | Condition | Plausible wrong outcome | Layer, owner and cell |
|---|---|---|---|
| RB-1 | A `user.cl` reload that changes a live product field's type, with the count kept, fails. `[errors: user.cl]` names `T` and says a restart is required. No `[updated: user.cl]` appears, and `(T.v (T "s"))` does not yield `"s"` (§14.8, §14.4) | The reload is accepted, as today: the origin identity compares only tag, count and flag. Or the refusal lacks the restart remedy, or carries the "reload persisted source" remedy | `test`: invert and rename `persist_external_edit_changing_field_type_reloads_control`. RED today |
| RB-2 | A structurally identical redeclaration reloads (§14.8, §18.5). (a) An edit changes only a function body beside an identical `T`. (b) An edit changes only `T`'s docstring, on the REPL-entered and file-loaded routes: `[updated: user.cl]`, `/doc T` shows the new text, the next defining turn writes the edited declaration once and not the prior one, and a cold restart shows the new text | Any redeclaration of a live type is refused. A docstring counts as structural. An identical structure is treated as a no-op, so the prior record is regenerated over the edit (the P5 defect again) | `test`: (a) `persist_external_edit_changing_defn_body_reloads_control`, unchanged. (b) Transpose both `persist_reloaded_field_type_edit_of_*` cells. Both are expected GREEN today. (b) is also the P5 safety fence |
| RB-3 | After a file-loaded `T` gains a field and the reload fails as in RB-1, `(defn h [] 2)` is rejected. A slash command shows `h` undefined; evaluation is blocked. `user.cl` is byte-identical to the saved edit. A second structurally different save fails again. After `/quit`, a restart that keeps the cache yields the two-field `T` without `[errors:`. A defining turn then regenerates the file with it (§14.8, §15.1, §18.5) | The turn is accepted and the edit overwritten, as observed today (ACT-0998 p2a). Or the turn is rejected but another caller rewrites the file. Or the turn is installed but not written. Or a repeated save establishes the layout, the restart serves the cached one-field `T`, or the retention outlives the restart | `test`: invert and rename `persist_reloaded_field_count_edit_survives_regeneration`. RED today |
| RB-4 | After the RB-1 failure, a save structurally identical to the live `T` reloads with `[updated: user.cl]`. Evaluation resumes, and a defining turn is accepted and regenerates the file from the saved content (§14.8, §14.4 item 4) | The retention is never released, or evaluation stays blocked | `test`: continue RB-1's session, or a sibling cell |
| RB-5 | Swapping the two fields of `T` in `shapes.cl`, which `reader` and the REPL import, fails as in RB-1: `[errors: shapes.cl]` names `T` and says a restart is required. `(read-a (T 1 2))` is refused and yields neither 1 nor 2. `/quit` is read, and the session exits within the harness timeout (§14.8, §14.4 items 2–3) | The session hangs; the failed imported reload hung 16 times in 20 runs of this shape ([ACT-1006](#act-1006--failed-imported-reload-hang-closed)). Or the reorder is admitted, or the dependent runs code for the old layout | `test`: invert and rename `watch_dependent_reads_reordered_fields_after_reload`. Accept only after 15 consecutive passes |
| RB-6 | A live redefinition that changes only a field's type is rejected under the same rule (§18.5). `(T.v x)` for an earlier `x = (T 7)` gives 7, and so does `(T.v (T 7))`. The next definition turn writes the `Int` declaration once, and a cold restart gives 7 | The reload and live cadences apply different rules; the live path accepts, as today | `test`: the [ACT-1008](#act-1008--live-field-type-change-accepted-closed) cell, with its value probe folded in. RED today. It completes ACT-1008 and does not gate §14.8 |

### Retired and inverted cells

| Cell | Disposition | Reason |
|---|---|---|
| `persist_external_edit_adding_product_field_reloads` | Retire | Its reload must now fail. As a refusal it repeats RB-3's first step. Today's identity already refuses a count change, so the cell discriminates nothing further. Its `wrong-reject` defect line is void, because §14.8 requires the refusal |
| `persist_external_edit_changing_field_type_reloads_control` | Invert to RB-1 | §14.8 forbids the reload this cell controlled for |
| `persist_reloaded_field_type_edit_of_repl_entered_type_survives_regeneration`, `…_of_file_loaded_type_…` | Transpose to RB-2(b) | Their precondition is forbidden. A permitted declaration edit still exercises the same record writer |
| `persist_reloaded_field_count_edit_survives_regeneration` | Invert to RB-3 | The edited layout must now survive on disk and be established at restart, not at regeneration |
| `watch_dependent_reads_reordered_fields_after_reload` | Invert to RB-5 | Field order is structural |
| `watch_dependent_reads_added_field_layout_after_reload` | Retire | It repeats RB-5's imported-module refusal. ACT-1006's own cell records the hang it observed |
| `persist_live_deftype_adding_product_field_rejected_and_not_written_neg` | Keep; comment only | Its claim that the reload twin "MUST be accepted" is false under §14.8 |

**RB-2(b) observables.** The file assertion discriminates P5. `/doc T` is
the leg for §18.5's live documentation. If `/doc` shows no type docstring at
all, `test` reports that to QA and does not drop the leg.

**RB-2(b) detection limit.** The P5 fix came before the transposed form, so
that form will not be observed RED. Detection rests on the field-type form's
recorded red-to-green and on fault M9 failing the declaration unit (bounded
adequacy above). Falsifier: with M9 reinstated, the transposed cells stay
GREEN.

### Module evidence (`dev`)

Write each unit RED first. Plant a fault only where a unit was not seen
failing before its production change.

- **Structural comparison, both polarities.**
  - Refused: field type, field order, field name and field count; a sum
    constructor added, removed or reordered; payload arity and payload type;
    type parameters; visibility.
  - Admitted: an identical declaration, a docstring-only change, a
    payload-label change and alpha-renamed parameters.
  - A sum type's visibility change carries the restart remedy, not the reload
    remedy.
- **Publication backstop, if one is added.** A synthesized member whose scheme
  changed is refused, and the table is unchanged. An alpha-equivalent scheme
  is admitted.
- **Retention state.**
  - Only a §14.8 refusal sets it; a type-error or parse-error reload does not.
  - A later failing save and `/reset` keep it. A successful reload of that
    module clears it.
  - No regeneration caller writes the retained file.
  - Admission rejects a turn that would regenerate the retained file and
    leaves the session unchanged. It admits a turn that regenerates a
    different file.

### ACT-1006 and this correction

- **The old reason is gone.** A structural reload no longer succeeds, so the
  path on which a dependent failed after one is gone.
- **The new reason: the failure itself.** §14.8's own failure, in an imported
  non-entry module, is the recorded hang shape. The refusal still fails after
  parsing, which is the supported hang condition.
- **What it gates.** ACT-1006 gates RB-5 only. It does not gate the
  entry-module conditions: the entry refusal hung in none of three or more
  runs. It does not gate design or `dev` start either.
- **How RB-5 can pass.** Either ACT-1006 is corrected, or the delivered
  failure path avoids the hang under the repetition standard. Fifteen
  single-session passes match ACT-1006's own fifteen-session standard.
- **Its own defect stands.** The type-error RED
  `watch_type_error_reload_of_imported_module_blocks_without_hanging` remains
  open, whatever RB-5 shows.
- **Recommendation.** The library-module case is §14.8's common one, so QA
  recommends that `sprint` schedule the ACT-1006 correction with this one.

### Residuals, not allocated

These are covered by units only.

- **`/reset` during a failure.** Falsifier: after an RB-1 failure, `/reset`
  and then a definition rewrites `user.cl`.
- **An agent write turn.** Falsifier: under `--features agent`, an accepted
  write turn during an RB-1 failure rewrites the file.
- **`/mod` into a failed non-entry module.** This is ACT-1006's second route.
  Falsifier: after an RB-5 failure, `/mod shapes` and then a definition
  rewrites `shapes.cl`.
- **Payload-label, type-parameter and visibility dimensions.** RB-1 and RB-5
  already show that the full rule is wired end to end.

Outside §14.8 (arch §4). Both are atomic refusals that keep their existing
messages:

- a class change between a type and a callable at reload;
- a constructor name reused by a different type.

The following stay open elsewhere:

- ACT-0998 face 2, for failed reloads caused by type or parse errors;
- ACT-1007;
- ACT-1005, which is deferred.

### Gate

`dev` completes its release gate before `review`. QA then judges adequacy
from:

- RB-1, RB-3 and RB-6 observed red to green;
- RB-2 and RB-4 GREEN;
- RB-5 passing 15 consecutive times, or recorded as blocked by ACT-1006;
- the persistence and watch binaries;
- one full `cargo nextest run --no-fail-fast`. Every RED in it must trace to
  an open filing; ACT-1006's cell is the expected one.

### Handoff to `test`

1. Author RB-1, RB-3, RB-4, RB-5 and RB-6 as REDs, and the RB-2(b)
   transposition. Rename each inverted cell for its new behaviour. Point each
   `// spec:` line at §14.8, or at §18.5 for RB-6.
2. Delete the two retired cells.
3. RB-2(b) keeps its `// defect: class=partial-record-update …` line, adding
   `fixed=S122` and the commit sha at commit. Its comment states two things:
   - the field-type form was RED before the fix;
   - the transposed form was not observed RED.
4. RB-1, RB-3 and RB-5 carry no `// defect:` line, because they are
   requirement cells.
5. RB-6 takes ACT-1008's line: `class=wrong-accept`, locus
   `src/redefine.rs::validate_guarded_redefinition`, with owner `/dev`.
6. Correct the stale twin sentence on the PR-2 cell.
7. Leave ACT-1006's cell unchanged.

## Restart boundary — final adequacy (2026-09-29)

**Basis.** `0272a5d9` plus the working tree. Test source hashes (sha256):

- `tests/repl_persist.rs` `973d1bf0…af27c`;
- `tests/repl_watch.rs` `3be88570…1cc6`.

Production hashes (sha256):

- `src/scheduler.rs` `4969e876…`;
- `src/worker.rs` `784de6dd…`;
- `src/redefine/type_structure.rs` `81f7d0d3…`;
- `crates/cranelisp-types/src/module.rs` `578344bd…`.

`dev` ran the full suite and the stress gates on the same sources:
`.local/s122-restart-boundary-src-dev-scratch/`. QA re-ran the `repl_persist` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
and `repl_watch` binaries (71 run, 68 passed) and the focused units (23/23),
logged in `.local/s122-restart-boundary-final-qa-scratch/`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Closure basis.** `0272a5d9` plus the working tree after the E1/E2 and R-1
corrections (sha256):

- `tests/repl_persist.rs` `92103e6c…db58`;
- `tests/repl_watch.rs` `1f662a05…21ae`;
- `src/session_v4/lifecycle.rs` `645f989e…4e8c`;
- `src/session_v4/persistence_tests.rs` `cded5210…dce3`;
- `src/scheduler.rs` unchanged.

Gates:

- after E1/E2: both binaries 71/71 and RB-5 15/15
  (`.local/s122-restart-boundary-repaired-binaries.log` and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-restart-boundary-repaired-stress.log`); <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- after R-1 and after the last test-source edit, in
  `.local/s122-restart-boundary-r1-dev-scratch/`: both binaries 71/71, RB-5 <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  15/15, `persistence_tests` 17/17, and RB-7 with U2 10/10;
- the full suite, 6336 passed, 1 skipped, 0 failed (118.9 s). The captured
  log is stdout-only and empty, so the summary line is taken from the `dev`
  session's tool output.

**Judgment: adequate.** The delivered behaviour meets RB-1 to RB-7, and the
full suite has no RED. Nothing remains open for this correction
([closure](#restart-boundary-closure)).

| ID | Class | Result on the final tree | Verdict |
|---|---|---|---|
| RB-1 | Acceptance, §14.8 | Observed RED before the fix, for the intended reason. GREEN now | Adequate |
| RB-2(a), RB-2(b) | Acceptance, §14.8 and §18.5; (b) is also the P5 safety fence | GREEN. (b) keeps its recorded detection limit | Adequate |
| RB-3 | Acceptance, §14.8 and §15.1 | Observed RED before the fix, including the mid-session snapshot leg. GREEN now | Adequate |
| RB-4 | Acceptance, §14.8 and §14.4 item 4 | Before the fix, RED only at its precondition. Its release legs could not fail while no §14.8 failure existed. GREEN now | Adequate. The "retention never released" outcome was proven detectable at the unit seam, where fault F4 fails `restart_required_stands_until_a_successful_reload`. With that fault, the e2e would fail too: the definition turn would be refused |
| RB-5 | Acceptance, §14.8 imported leg | Every behavioural leg held in 15 of 15 sessions before E2. After E2, GREEN in 15 of 15 consecutive stress iterations, before and after R-1 | Adequate |
| RB-6 | Acceptance, §18.5; also a safety fence for the reinterpretation of live values | Observed RED before the fix, including a SIGSEGV. After E1, GREEN | Adequate. Defect record: [ACT-1008](#act-1008--live-field-type-change-accepted-closed) |
| PR-2 | Acceptance, §18.5 field count | After E1, GREEN with every leg run, including the file and cold-restart legs | Adequate |
| RB-7 | Acceptance, §14.8 bullet 1 and retention, beside a standing failure | `dev` unit `structural_reload_beside_a_failed_module_reports_its_own_refusal`: RED before the fix in every invocation, each time with another module's error. GREEN after, 10 of 10 | Adequate |
| U2 | `dev` module evidence, §14.8 release beside a standing failure | `reload_beside_a_failed_module_succeeds_and_lifts_its_restart_marker`: RED before the fix deterministically (a successful reload returned another module's error). GREEN after, 10 of 10 | Adopted as RB-7's deterministic discriminator. It needs no `test` condition |

**Evidence defects**, both corrected by `test` and GREEN, are in
`.local/s122-restart-boundary-test-classification.md`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

- **E1.** §14.8 requires the refusal to identify the type, and the REPL
  names types fully qualified. So "no echo" is matched as the absence of
  `; deftype`.
- **E2.** RB-5 requires `/quit` to be read and the session to exit within the
  timeout, not with status 0. The exit status of 1 on `/quit` while a module
  error stands is present at HEAD (`src/main.rs` REPL epilogue). The leg is
  replaced by a normal-exit, not-a-signal check, which keeps the crash
  discrimination.

No language question is raised.

**RB-6 diagnostic.** RB-6 requires rejection, not a particular diagnostic.
Both refusal layers are unit-evidenced:

- **Int.** `type_structure::tests::*` refuses every §18.5 facet, and
  `error_names_type_and_restart_not_reload` checks the message.
- **Types backstop.** Its refuse and admit units carry detection proofs
  M1–M4.

The int refusal is the one users see. No further diagnostic condition is
allocated.

### ACT-1006 — failed imported reload hang (closed)

- **Defect.** After a watched module that another module imports failed
  after parsing, the reload never completed: no notification, and `/quit`
  never read (§14.4 item 3, §14.2 step 5). Most sessions hung, not all.
  Repro: `tests/repl_watch.rs::watch_type_error_reload_of_imported_module_blocks_without_hanging`.
- **Mechanism: confirmed at its seam.** The importer's pool worker, in
  `block_on_first_unready_closure_member`, registered as a waiter on the
  already-`Failed` dependency after that dependency's failure cascade had
  drained its waiters. The foreground completion wait then parked when it
  scanned the stranded importer before the failed module.
  - Control: within one run, a completed and a hung session showed the same
    stranded waiter and differed only in the wait's scan order.
  - Replanting the fault reproduced the hang with an identical dump;
    restoring the fix returned the cell to GREEN.
  - Design lead (b), the stranded `Blocked` importer, was the participant;
    lead (a), the scan order, was the amplifier.
- **Class:** `lost-wakeup`. **Entered at** the one waiter registrant without
  the `Failed` fast path; coverage let it through because every earlier §14
  watch cell failed its reload by parse error, which never reaches the
  barrier.
- **Correction evidence:** both barriers share `failed_closure_member_locked`
  (design [error cascade §4.1](../../design/int/step9-error-cascade.md#41-cascade-construction));
  `scheduler::tests::atomic_barrier_gate_fails_importer_of_already_failed_member`
  was observed RED, then GREEN; the cell passed 75 of 75 sessions; the
  parse-error and accepted-reload controls stayed GREEN. The cell carries its
  `// defect: class=lost-wakeup … fixed=S122` line.

### ACT-1008 — live field-type change accepted (closed)

- **Defect.** A live same-name `deftype` that changed only a field's type was
  accepted, although REPL §18.5 requires a structurally different
  redeclaration to be rejected atomically and forbids reinterpreting existing
  values under a changed layout. Repro:
  `tests/repl_persist.rs::persist_live_deftype_changing_field_type_rejected_and_not_written_neg`
  (RB-6).
- **Memory-unsafe face, observed.** In `test`'s pre-fix RED run
  (`.local/s122-restart-boundary-test-scratch/red-run2.log:36–43`), after <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `(defn x [] (T 7))` the `String` redefinition echoed `; deftype`, and
  `(T.v (x))` ended the process with SIGSEGV: the `Int` payload was read as a
  heap pointer. `user.cl` held the rejected declaration, so the cold restart
  was error-blocked. The SIGSEGV is a face of the `wrong-accept`, not a
  separate defect.
- **Class:** `wrong-accept`. **Entered at** the int redefinition design and its
  coverage: the live-turn guard had no §18.5 structural comparison, the types
  origin identity compared only tag, field count and internal flag, and no
  cell exercised §18.5 beyond PR-2's field count.
- **Correction evidence.** Two layers now prevent a changed constructor or
  accessor scheme from being published:
  - int's §18.5 comparison, `redefine::type_structure::structural_type_change`,
    at all three validation callers (prepare, plan, commit);
  - the types backstop, `validate_publication_collision`, which is structural
    at the only publication gate. With the int policy absent, it alone turned
    RB-6 GREEN.
- RB-6 was observed RED, including the SIGSEGV, then GREEN with every leg
  run. Its value probe observes the property end to end, and it carries
  `// defect: class=wrong-accept … fixed=S122`.

### Src review R-1 — a reload's outcome beside a standing failure

- **Defect, substantiated by inspection.** `reload_module` takes its outcome
  from `wait_inmem_complete_blocking`, which returns the error of the first
  `Failed` module in `HashMap` order, and reads the module's structural
  refusal record straight after it. The watcher plan reloads a root before
  its importers, so after any failed reload of the root, the importers still
  stand `Failed` during the next one.
  - Face (a): the `[errors: <file>]` notification carries another module's
    stale error, so it neither names the type nor states the restart
    (§14.8 bullet 1).
  - Face (b): the refusal record can be read before the reloaded module is
    terminal, so the restart marker is missed and §14.8 retention has no
    carrier.
  - This is not the ACT-1006 lost wake-up: no waiter is stranded.
- **Class:** `wrong-scope-lookup` — the reload's outcome is read at
  whole-scheduler scope, not from the reloaded module.
- **Where it entered:** `design/int/repl-lifecycle.md` §1.3.1 accepts that
  the completion wait's error can name another module, which is weaker than
  [REPL §14.8](../../repl/spec/14-file-watching.md#148-structural-type-changes-require-restart);
  `dev` realised it faithfully. Coverage: no condition placed a
  structural reload beside a standing `Failed` module.
- **Correction, closed.** `design`(int) ruled that a reload's outcome is the
  reloaded module's own terminal state (`repl-lifecycle.md` §1.3 Outcome).
  `reload_module` now waits with `wait_module_inmem_complete_blocking` on
  that module alone. The finding-scoped `review`(src) found R-1 closed, with
  no blocking finding.
- **RB-7 — `dev` module unit, acceptance for §14.8 bullet 1 and retention.**
  - Seam: `CompilerSession::reload_module`, beside the restart-required units
    in `src/session_v4/persistence_tests.rs`.
  - Setup: a module with a live `deftype T`, and an unrelated module standing
    `Failed`. Save a structural edit of `T` and reload the first module.
  - Observe: the returned error names `T` and the restart remedy, not the
    other module's error; `restart_required` maps the module to `T`.
  - Plausible wrong outcome: the other module's error, and no marker.
  - Control: the same reload with no other `Failed` module, which passes
    before the fix (the existing restart-required unit).
  - The defect fires only when the failed module precedes the reloaded one in
    iteration order. The unit repeats the scenario over fresh sessions, each
    with a fresh hash seed, so a run under the defect fails with probability
    at least 99%.
  - Observed RED before the correction for the intended reason, then GREEN.
  - No `test` condition: the defect is outcome selection shared by every
    reload caller, and RB-1 to RB-5 already evidence the watcher's rendering
    of the returned error. An e2e would only add an order-probabilistic
    repeat of the unit.

### Residuals

- **The foreground completion waits are order-dependent.**
  `wait_inmem_complete_blocking` and `wait_object_complete` stop at the first
  incomplete module. R-1 is this shape's outcome face at `reload_module`,
  corrected at that caller. The residual below is its stranding face only.
  - Grade: asserted, with a named falsifier. With the barrier corrected, no
    observed path strands a module.
  - The two waiter registrants, `block_for_typecheck` and
    `block_on_first_unready_closure_member`, each check for `Failed` under the
    lock. A future third registrant could reintroduce the stranding.
  - Falsifier: a hung session whose dump shows a waiter on a `Failed` module,
    or a stranded module with no `Failed` dependency.
  - Structural option, not allocated: refuse inside `add_waiter_locked`, so
    one decision point covers every registrant. This is `design`(int) or
    `dev` at `sprint`'s discretion.
  - Checking every module for `Failed` inside the wait would hide stranding,
    not cure it. It is not recommended.
- **A reload that adds an import of a cache-restored module** (R-1 review
  A-1). A cache-restored module enters `TypecheckDone` before its object is
  loaded, and the signature barrier opens on `TypecheckDone`. So a reload
  that first imports such a module can return `Ok` before that module's
  in-memory load completes. The every-module wait covered this when no
  module stood `Failed`; the per-module wait does not.
  - Grade: asserted, with a named falsifier. The hazard is a call through an
    unpopulated GOT slot (`null-got-slot`). It rests on source reading only;
    no run reached the window.
  - The same shape predates R-1 on the eval path, whose per-module
    dependency wait does not await a cache-restored transitive dependency.
    Reverting R-1 therefore would not remove the class.
  - Falsifier: a reload that adds an import of a module with a valid cache
    entry, then an immediate call into that module through the reloaded
    module, crashes or observes an unloaded slot.
  - Owner: `design`(int) records this limit in `repl-lifecycle.md` §1.3
    Coverage. A structural option is to make a reload's completion include
    the in-memory load of the dependencies it newly registered, which would
    also cover the eval path; `sprint` may schedule it. It is not required for
    this acceptance.
- **`/mod` into a failed cache-installed module.** This route reaches the same
  corrected barrier, so the correction covers it by construction. No cell.
  - Falsifier: after an RB-5 failure, `/mod shapes` followed by a definition
    hangs or rewrites `shapes.cl`.
- **Reordering fields of the same type.**
  - This is memory-safe: every position keeps its type.
  - The types backstop cannot see it (types review A1). The int guard owns it,
    and it is evidenced by RB-5 on the reload route and by the field-order
    unit.
  - A2, which asks the types refuse unit to match its specific `WrongState`,
    stays advisory. Planted faults M1–M3 already showed the unit fails for the
    intended reason today.
- **Agent write turns.** Evidence is only the feature-gated units, with faults
  F10 and F7a. The agent e2e lane was not run.
- **The `/quit` exit status while an error stands** is unspecified. It is
  observed, not filed.
- **Src review advisories, accepted without new evidence.**
  - A-1: when one cluster changes two types, the refused type is the first
    found in `HashMap` order. §14.8 needs one named type, and admission uses
    the same record, so the variation is cosmetic.
  - A-2: a type-parameter reorder, a sum constructor rename and the
    `Ctor.internal` flag have no unit of their own. Each is compared directly
    by the §18.5 comparator; a parameter reorder also changes the
    constructor scheme, which the types backstop refuses independently.
  - A-3: an importer failed at the barrier fast path reads
    `module '…' failed`, and one failed by the cascade reads
    `dependency '…' failed`. Both name the failed dependency; §14.3 fixes
    no wording.
  - A-4: the structural refusal is located at `Span::SYNTHETIC`, short of
    the §5.1 location MUST. The watcher route is located by its
    `[errors: <file>]` header, and existing reload failures share the gap.
    Falsifier: a live-turn refusal whose output gives the user no way to
    find the rejected form.
- **Out of scope:** ACT-0998 face 2 stays open, ACT-1007 stays separate, and
  ACT-1005 stays deferred.

### Restart boundary closure

- **Met:**
  - E1 and E2 are applied and GREEN, including PR-2 in full and RB-5 at 15
    consecutive iterations;
  - R-1 is corrected, RB-7 and U2 were observed RED then GREEN, RB-1 to
    RB-5 stayed GREEN, and the finding-scoped review closed R-1;
  - the ACT-1006 cell carries its past-tense comment and its
    `class=lost-wakeup` line. ACT-1006 is deleted; its record is
    [its subsection](#act-1006--failed-imported-reload-hang-closed);
  - RB-6's `// defect:` line carries `fixed=S122`, and its comment records
    the pre-fix SIGSEGV and describes its value probe directly. The edit is
    comment-only: `tests/repl_persist.rs` is now `98e3eb15…bb4a`, and
    reverting only the RB-6 and RB-5 comment lines reproduces the
    closure-basis `92103e6c…db58`.
    ACT-1008 is deleted; its record is the
    [subsection above](#act-1008--live-field-type-change-accepted-closed).
- **Open:** nothing for this correction.
- **At commit:** each S122 `fixed=S122` line gains the commit sha.

## Failed-reload lock and removed definitions — evidence delta (2026-09-29)

> **Superseded (2026-10-01).** This section and the records after it cite
> "§14.5 item 5", the per-module lock. The session lock replaced it; its
> conditions are in
> [Session lock — evidence delta](#session-lock-quit-status-and---test-environment--evidence-delta-2026-10-01).

**Basis.** Checkpoint `63605970`: 6336 passed, 1 skipped. QA read the source
and ran nothing. The session could not execute the binary, so no probe ran.

**Authority.**

- REPL §14.5 item 5 and §14.6 ([file watching](../../repl/spec/14-file-watching.md)),
  and §15.1 and §15.2.3 ([session persistence](../../repl/spec/15-session-persistence.md)).
- REPL §14.2 step 2 ([file watching](../../repl/spec/14-file-watching.md)),
  for ACT-1007.
- The user's 2026-09-29 ruling
  ([SPRINT](../../sprints/archive/sprint-122.md#general-failed-file-policy--2026-09-29)),
  as `spec` recorded it in the working tree. Its reports are
  `.local/s122-failed-reload-policy-spec-result.md` and <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-failed-reload-restart-spec-result.md`; the second adds the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  startup parse-failure lock.
- [ACT-1009](../../sprints/actions/ACT-1009-repl-restore-last-known-good.md)'s
  recovery command is out of scope. No condition anticipates it.

**Judgment: ready.** Every observable below can be reached through the
binary. No language question is open.

### Readings adopted

- **A cascade-failed dependent is locked, and it is released by its own
  successful recompilation.** This is spec's recorded reading. §14.6 releases
  a module when "the offending file is fixed and saved" and the
  recompilation succeeds. So a fixed dependency, followed by the dependent's
  successful cascade recompilation, releases the dependent without a save of
  the dependent's own file.
- **The turn refusal's wording is not normative.** Cells observe whether the
  session and the file stay unchanged, not the message.

### Conditions

All are acceptance evidence for the cited section. All are `test` cells in
`tests/repl_persist.rs`, beside RB-3 and RB-4, reusing `save`, `turns`,
`error_blocks` and `Legs`.

| ID | Condition | Plausible wrong outcome | Expected before the fix |
|---|---|---|---|
| FL-1 | `user.cl` holds `(defn g [] 1)`. **Save** `(defn g [] (undefined-name 1))`: `[errors: user.cl]` lists the error, `(defn h [] 2)` is rejected, `/sig h` shows `h` undefined, `(g)` is refused, and `user.cl` is byte-identical to the save. **Save** a parse error: the file fails again and the lock stands. `(defn h [] 2)` is still rejected, and `user.cl` equals the second save. **Save** `(defn g [] 5)`: `[updated: user.cl]`, `(g)` gives 5, and `(defn h [] 2)` is accepted. `user.cl` then holds `g` 5 and `h` exactly once each, and no `undefined-name` (§14.5 item 5, §14.4 item 4, §15.1) | The definition turn is accepted and overwrites the edit (ACT-0998 p2b). The turn is rejected, but another caller rewrites the file. A second failure clears the lock. The lock is never released | RED at the rejection and file legs |
| FL-2 | As FL-1's first save, but from a clean state with an unparsable save (`(defn g [] `): the turn is rejected, `h` is undefined and the file is byte-identical. **Restart** (`run_again`, cache kept): the load failure is reported and a prompt is reached. `(g)` is refused and does not give 1. `(defn h [] 2)` is rejected, and `user.cl` is still byte-identical. **Save** `(defn g [] 5)`: `[updated: user.cl]`, `(g)` gives 5, and a definition is accepted (§14.5 item 5, §14.6, §15.2.3 parse paragraph) | The parse path returns before the module is re-registered, so a lock set only on a scheduler failure misses it (`reload_module`). At restart: the stale cache serves `g` 1; startup keeps the text as a failed form but admits the definition (today's `degraded_form_load` shape); or the file is not watched after a degraded startup, so the lock never releases | RED at the in-session rejection leg (ACT-0998 p2c) and at the restart rejection leg |
| FL-3 | `user.cl` imports `val` from `mymod.cl`, and also holds `(defn g [] 1)`. Save a type error to `mymod.cl`: `[errors: mymod.cl]`. `user`, which failed in the cascade, rejects `(defn h [] 2)`, and `user.cl` is byte-identical to its initial content. Save a fix to `mymod.cl`: both modules reload, `(defn h [] 2)` is accepted, and `user.cl` keeps the import and `g` and adds `h` (§14.5 item 5 for a cascade-failed dependent, §14.6) | The lock is keyed to the changed file alone, so a definition in the failed dependent regenerates `user.cl` from a cleared or partial table. Or the dependent is never released | Expected RED at the rejection leg. If it passes before the fix, report the observed turn output to QA, and do not force a RED |
| RM-1 | `user.cl` holds `(defn g [] 1)` and `(defn h [] 2)`. `(h)` gives 2. Save only `(defn g [] 1)`: `[updated: user.cl]`, `(h)` does not give 2, and `/sig h` reports `h` undefined. Control: `(g)` gives 1. `(defn k [] 3)` then regenerates `user.cl` with `g` and `k`, and without `h` (§14.2 step 2, §15.1) | The reload publishes over the prior bindings and never retires `h`, so `h` stays callable (ACT-1007 D4). A regeneration then writes `h` back to disk | Unknown: this is ACT-1007's current reproduction |
| RM-2 | `lib.cl` defines `g` and `h`, and an importer imports both. Save `lib.cl` without `h`: `[updated: lib.cl]`, the importer reports `[errors: <importer file>]`, and `(h)` does not give 2 (§14.2 steps 2 and 4) | The export or import records keep `h`, so the dependent reloads and calls the old code, or crashes through a stale slot | Unknown |

### RM-1 outcome protocol (ACT-1007)

The last observation of ACT-1007 predates the P3/P4 change to `reload_module`,
so `test` runs RM-1 first, on the current tree.

- **RED, with `/sig h` still showing `h`.** The retention hypothesis holds.
  Commit RM-1 and RM-2 unignored, with
  `// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs::reload_module found=S122 owner=/dev`.
  Under that class, a successful replacement leaves the omitted binding at its
  previous generation. QA reclassifies if `design` places the writer
  elsewhere.
- **RED, with `/sig h` undefined but `(h)` giving 2.** The stale behaviour is
  in the GOT or in the code, not in retention. Commit the RED without a
  `// defect:` line and return the finding to QA for classification before
  `design` starts.
- **GREEN.** The defect no longer reproduces. RM-1 and RM-2 stay as permanent
  regression cells without a `// defect:` line. QA retires ACT-1007, and no
  `design` or `dev` work follows.

### Existing evidence reused

- **§14.8 cause of the lock:** RB-3 and RB-4. Their legs now also evidence
  §14.5 item 5.
- **Evaluation block and release:**
  `watch_errors_block_evaluation_no_last_known_good` and
  `watch_clears_error_state_when_subsequent_edit_fixes_source`.
- **Liveness of a failed imported reload:**
  `watch_type_error_reload_of_imported_module_blocks_without_hanging`.
- **Over-locking fence.** The three §15.2.3 startup cells use a backing file
  that parses (`STARTUP_BROKEN`). They must stay GREEN, because a definition
  repair is still admitted there. A lock generalised to every error-set
  member fails them.

### Module evidence (`dev`)

Write each unit RED first. Extend the units in
`src/session_v4/persistence_tests.rs`.

- **Lock set.**
  - Each reload failure sets the lock: a read failure, a parse failure, a
    typecheck failure and a §14.8 refusal.
  - So does a dependent that fails in a watcher plan.
  - A startup load that parses but fails does not. A startup parse failure
    does.
- **Lock lifecycle.**
  - The lock stands across a later failure of another cause, `/reset` and
    `/mod`.
  - Only the module's own successful reload clears it, including beside
    another module standing `Failed`.
  - A locked module is always in the error set.
  - Extend `restart_required_stands_until_a_successful_reload` to cover this.
- **Admission and the chokepoint.**
  - A definition or structural turn in a locked current module is rejected,
    and the session is unchanged.
  - A turn in another module is admitted.
  - `regenerate_backing_file` writes nothing for a locked module.
  - The agent's submit and document edits are refused. Extend
    `agent_writes_refused_before_consent_in_restart_required_module` with a
    lock that is not structural.
- **The §14.8 refusal** still names the type and the restart remedy
  (existing units).
- **Removal (after RM-1 reproduces).** A reload whose source omits `h`
  leaves no `h` binding in the module's table, and the binding of the
  retained `g` is unchanged.

### Inputs `design`(int) must settle before `dev`

These are routed through `sprint`. QA makes no condition of them.

- Extend retention in `session-persistence.md` §2.4.4 and in
  `repl-lifecycle.md` §1.3 and §1.3.1. Both still say "no module lock",
  admit definition turns after a failed reload, and treat a restart as a
  release. Also align `int.md`.
- The superseded T1 CS-3 floor (`session-transaction.md` §10) promises to
  release its block when the recorded failed forms are repaired, never a
  lockout. If the lock is set inside `reload_module`, that residue becomes
  a lockout. Design states its treatment. The path is suspected
  unreachable, so no cell is allocated.
- Record the retirement of an omitted callable in `session-transaction.md`
  §7.3, only if RM-1 reproduces.

### Residuals, not allocated

- **After a parse-failed reload, the old definitions stay live.**
  `reload_module` returns before re-registration, but §14.5 items 1–2 say
  they are unavailable. Evaluation is blocked, so only introspection can
  show them. This predates the batch.
  - Falsifier: `/sig g` after FL-2's first save shows `g`.
- **Removing a type, trait, impl or macro.** §14.2 step 2 names only
  removal. No settled observable covers a removed type with live values, so
  QA invents none.
  - Falsifier: a removed `deftype` is still constructible after an
    `[updated:]` reload.
- **Agent write turns** have only feature-gated unit evidence. The agent e2e
  lane is not run.

### Gate

- FL-1 and FL-2 observed RED, then GREEN.
- FL-3 observed RED then GREEN, or recorded as GREEN before the fix, with
  its refusal output.
- RM-1 and RM-2 dispositioned under the protocol.
- The RB cells and the §15.2.3, watch and persistence binaries stay GREEN.
- RB-5 passes 15 consecutive times if the change touches `scheduler.rs` or
  `worker.rs`.
- One full `cargo nextest run --no-fail-fast`, in which every RED traces to
  an open filing.

### Handoff to `test`

1. Author FL-1 to FL-3 and RM-1 to RM-2, with `// spec:` lines citing the
   sections above. Run RM-1 first and follow its protocol.
2. FL-1 to FL-3 are requirement cells for the 2026-09-29 ruling, so they
   carry no `// defect:` line, as RB-1 and RB-3 do not. RM-1 and RM-2 carry
   a line only as the protocol directs.
3. Add §14.5 item 5 to the `// spec:` lines of RB-3
   (`persist_structural_reload_failure_keeps_saved_edit_until_restart`) and
   RB-4 (`persist_compatible_save_after_structural_reload_failure_releases_the_file`).
   The retention text moved there from §14.8.
4. Report each pre-fix outcome, with test source hashes.

## Failed-reload lock and removed definitions — final adequacy (2026-09-29)

**Basis.** `63605970` plus the working tree. Source diff (`src`, `crates`,
`tests`, `stdlib`, Cargo files) sha256 `c4c66cc6…9f0a`; `crates/` unchanged;
`tests/repl_persist.rs` `f740ac6d…aa7ae8`. The binary the fresh runs and
probes exercised is not established. The hash QA recorded, `b6f373e9…04b6`
(09:37:56), is its `cargo build` artifact
(`target/debug/deps/cranelisp-7014148730ec400b`). The nextest run then <!-- doc-check: literal reason="Build output path named on purpose" -->
re-pointed `target/debug/cranelisp` to its own build, `a03189dd…d761` <!-- doc-check: literal reason="Build output path named on purpose" -->
(09:32:20), as `test` observed. Both were built from the same source, and no
`src/` edit followed 09:31:59, so the results stand; only the attribution is
corrected. Inputs: the test,
design, arch, dev and design-close results, and the review
(`.local/s122-reload-cleanup-review-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Judgment.**

- **Module lock (FL): adequate.** It is ready for acceptance within its
  allocation.
- **Removal (RM): not ready.** Concrete functions are evidenced, but review
  R1 needs a correction, R3 needs a unit correction, and G2 is a regression
  that needs a user decision (ACT-1007).
- **ACT-1010 M1:** a new defect against §14.6, found in the same surface. It
  needs a fix or carry decision.

### Executed evidence

| Evidence | Result | Class |
|---|---|---|
| FL-1–FL-3 | RED before the fix (test), GREEN in dev's run and in QA's fresh run | Acceptance, §14.5 item 5, §14.6, §15.1, §15.2.3 |
| RM-1, RM-2 | RED before the fix, GREEN after | Acceptance, §14.2 step 2 (concrete) |
| `repl_persist` + `repl_watch`, fresh binary | 76 of 76 passed. Includes RB-1–RB-5, the three §15.2.3 startup cells, watch block/release and imported-failure liveness | Safety fences |
| RB-5 under `--stress-count 15` | 15 of 15 (dev) | Safety fence |
| Lock and removal units | RED first, then GREEN. Planted faults on the origin filter, the referer scan and the refusal each detected (dev) | Module evidence |
| Full suite (dev) | 6354 run: 6353 passed, 1 skipped, 1 failed. The failure was the `citation_drift` anchor, now repaired; `citation_drift` 3 of 3 | Maintenance check |
| Agent units | 138 of 138 (dev). The agent e2e lane was not run: its launcher needs an approval this session lacks | Residual |
| QA probes, `.local/s122-reload-cleanup-final-qa-scratch/` | Same-module `g` calling an omitted `h`: `[errors:]` located at `g`, module locked, file kept. A dependency that failed a watcher reload refuses a `/mod` definition. G1, G2, M1 and M2 are in the actions | Diagnostic observers | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

### Review findings

- **R1, whole source by default.** Correction in this batch. `dev` adds
  positive whole-source provenance, with units: a dispatch with no stored
  continuation over a populated table retires nothing, and the
  degraded-startup placeholder retires nothing. `design`(int) aligns the
  §7.3.1 wording. There is no new e2e condition: the fallback has no public
  trigger, and the §15.2.3 startup cells fence degraded startup. One
  finding-scoped re-review follows.
- **R2, confirmed by QA** as ACT-1007 G2. `test` records it as RM-4. The
  remedy is decided with G1.
- **R3.** A weak module witness, returned to `dev`: drop the generic "keeps"
  leg. RM-3 is the durable record.
- **Mechanical.** The RM notation goes to `test`, below. The `src/AGENTS.md`
  degraded-startup note goes to `dev`.

### Allocation to `test`

Each cell is failing and unignored, in `tests/repl_persist.rs` beside RM-1.

| ID | Condition | Plausible wrong outcome | `// defect:` |
|---|---|---|---|
| RM-3 | `user.cl` holds `g`, `h` and `(defn id [x] x)`, and `(id 5)` gives 5. A save of only `g` reports `[updated:]`. `(h)` fails (control). `(id 5)` does not give 5, `/sig id` reports it undefined, and the next definition's regeneration has no `id` (§14.2 step 2, §15.1) | `id` stays live and is written back (observed) | `class=partial-record-update locus=crates/cranelisp-types/src/module.rs::plan_staged_publication found=S122 owner=/dev` |
| RM-4 | `user.cl` holds `(defn h [] 2)` and `(defn wrap [x] (let [y (h)] x))`. A save of `(defn g [] 1)` reports `[updated: user.cl]` and no `[errors:`. `(g)` gives 1, a definition is accepted, and `/sig wrap` and `/sig h` report them undefined (§14.2 step 2, §14.5) | Refused and locked (observed), or updated with stale `wrap` and `h` (as at `63605970`) | `class=wrong-reject locus=src/worker.rs::refuse_removed_referers found=S122 owner=/dev` |
| M1 | ACT-1010 M1: after a startup failure of an imported `lib.cl`, `/mod lib` plus a definition leaves the failing `keep-me` source in `lib.cl`. Rejecting the turn or retaining the source both conform. In-session control: the same failure from a save refuses the turn (§14.6, §14.5 item 5) | The file is overwritten (observed) | `class=release-path-bypass locus=src/session_v4/lifecycle.rs::recover_startup_failure found=S122 owner=/dev`, provisional until `design` places the mechanism |

**RM-1/RM-2 notation (comment only).** Replace the locus with
`src/worker.rs::finish_prepared_commit`. The RM-1 protocol reserved this
reclassification. The prepared commit composed the publication decisions and
retired no omitted key; `reload_module` only drove it. Rewrite the "DEFECT
(open)" prose in the past tense, and add `fixed=S122/<sha>` at commit.

### Residuals, not allocated

- **Introspection after a failed reload.** The prior definitions stay visible
  to `/sig`, for every failure cause and not only a parse failure (§14.5
  item 2). Falsifier: `/sig h` after the `g`→`h` refusal lists `h`.
- **Type, trait, impl and macro removal.** No settled observable.
- **T1 residue reach**, recorded by design and asserted, not measured
  (`int.md` §16.0).
- **A top-level expression in a module file** that names a removed function
  fails closed without a location (design-close).

### Gate for the correction visit

- R1 units RED, then GREEN; R3 changed.
- `repl_persist` and `repl_watch` GREEN, apart from the allocated REDs.
- RB-5 passes 15 consecutive runs, because R1 touches the scheduler.
- One full `cargo nextest run --no-fail-fast`, in which each RED traces to
  ACT-1007 or ACT-1010.

### ACT-0998 — failed-reload edit loss (closed)

- Face 1 (§14.8) closed with the
  [restart boundary](#restart-boundary--final-adequacy-2026-09-29).
- Face 2 is realized by FL-1–FL-3, which went RED and then GREEN on the fresh
  binary, and a watcher-failed dependency also refuses `/mod` definitions.
  The delta gate is met, and the §15.1 row and the §14.5 and §14.6 bands are
  restored.
- The startup-failed dependency face is outside ACT-0998's watcher scope and
  moves to ACT-1010. QA deleted ACT-0998; this subsection is its record.

## Failed-reload lock and removed definitions — correction adequacy (2026-09-29)

**Basis.** `63605970` plus the working tree.

- The source diff (`src`, `crates`, `tests`, `stdlib`, Cargo files) has
  sha256 `869ecd60…48be32`. This matches dev's report, and review and QA each
  re-derived it. `crates/` is unchanged.
- `tests/repl_persist.rs` is `ada52e7b…f475dc`.
- QA hashed the binary after its own run. `target/debug/cranelisp` is a <!-- doc-check: literal reason="Build output path named on purpose" -->
  hardlink to `target/debug/deps/cranelisp-edacda00632be5a0`, sha256 <!-- doc-check: literal reason="Build output path named on purpose" -->
  `2408e889…acb510`, built at 10:54:52. The run rebuilt nothing, and no
  source file is newer than the binary.
- Inputs are the correction reports from `design`, `test` and `dev`, plus the
  review (`.local/s122-reload-cleanup-correction-review-result.md`). Review <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  found that no finding survives.

**Judgment (this correction only, not the sprint).**

- **R1, positive whole-source provenance: adequate.**
- **R3: adequate.**
- **ACT-1010 M1: adequate.** M2 stays open as a `spec` question.
- **Removal (RM) is still not ready.** RM-3 and RM-4 are RED, pending the
  user's decision on generic removal (ACT-1007). They are known REDs, not an
  accepted carry. Concrete removal and the module lock are delivered.
- **ACT-1011 is a new observed defect.** It predates this correction and the
  correction fails closed on it, so it is a next-basket item.

### Executed evidence

| Evidence | Result | Class |
|---|---|---|
| R1 Placeholder units: a dispatch with no stored continuation, and recovery's empty re-registration | RED before the fix (`h` retired; slot 1 tombstoned and re-minted as 3), GREEN after (dev) | Module evidence |
| R1 plants: `continuation_with` passing `Increment`; `reload_module` using `source` | Each detected, with a control that stayed GREEN (dev) | Module evidence |
| R3 | The generic "keeps" leg is removed. RM-3 is the open record | Module evidence |
| M1 unit `startup_failed_dependency_is_locked_and_the_entry_is_not` | RED (`lib` lock `None`), then GREEN (dev) | Module evidence |
| M1 cell `persist_mod_definition_keeps_dependency_source_failed_at_startup` | RED before the fix (test: `lib.cl` became `(defn z [] 1)`). GREEN in dev's run and QA's fresh run | Acceptance, §14.6 and §15.1 |
| `repl_persist` + `repl_watch` + `citation_drift`, QA fresh run | 82 run: 80 passed. The 2 failures are RM-3 and RM-4, on the legs `test` recorded before the fix | Safety fences; known REDs |
| RB-5 under `--stress-count 15` | 15 of 15 (dev) | Safety fence |
| Full suite (dev) | 6361 run: 6359 passed, 1 skipped, and 2 failed (RM-3 and RM-4). No source changed after it, so QA reused it | Release evidence |
| `cranelisp` lib units | 943 of 943, and 1083 of 1083 with `--features agent`, including 138 agent units (dev) | Module evidence |
| QA probes, `.local/s122-reload-cleanup-correction-qa-scratch/` | ACT-1011, below | Diagnostic observer | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

The gate for the correction visit is met. Each RED traces to ACT-1007.

### Review observation 1: cascade intermediates

Design named a falsifier: after a fix to a startup-failed `base`, a
cascade-locked `lib` still refuses. Review inferred from source that it would
not fire. The probes contradict that inference: the falsifier fires. They
also show that the missing cascade predates the correction.

- **After the correction.** The fix reports only `[updated: base.cl]`.
  - `lib` and the entry stay failed, and a `lib` definition is refused.
  - `lib.cl` is kept.
  - A changed save of `lib.cl` releases `lib`.
- **Before the correction** (`b6f373e9…04b6`), the fix did not recompile the
  dependents either. A `lib` definition was accepted and rewrote `lib.cl`
  without `f`.
- **In-session control.** Cascades all three files.
- **Scheduler trace.** The startup reset untracks every failed module, and
  the import fast path treats the untracked `lib` as typechecked.

This is filed as ACT-1011 (P11). The correction turns a loss of authored
source into a refusal with a save exit, so ACT-1011 does not block it.

### Mechanical items at commit (no role cycle)

- The M1 cell's comment, `test` notation:
  - rewrite the "DEFECT (open)" prose in the past tense;
  - drop "provisional until design places the mechanism";
  - add `fixed=S122/<sha>`.
- Design placed the mechanism at `recover_startup_failure`. The recovery
  reset lifted `lib`'s failed state, which is the sibling face the vocabulary
  names, so the class `release-path-bypass` holds.
- RM-1 and RM-2 take `fixed=S122/<sha>`, as the final adequacy directs.

### Residuals, carried forward

The residuals of the [final adequacy](#failed-reload-lock-and-removed-definitions--final-adequacy-2026-09-29)
stand unchanged. The agent e2e lane was not run. ACT-1009 restoration stays
explicitly deferred.

## Whole-file rebuild and qualified dependents — final adequacy (2026-09-29)

**Authority.**

- The user's rulings of 2026-09-29:
  - a reload rebuilds the whole file into an empty namespace at the
    completed-turn boundary;
  - every dependent reached by a fully-qualified function or type reference
    is invalidated, and it error-locks if it no longer compiles;
  - REPL increments are unchanged;
  - the §14.8 restart boundary for a structural type change stays.
- REPL §14.2 steps 2–4, §14.5, §14.6, §14.8 and §15.1.
- Design: [session transaction §7.3](../../design/int/session-transaction.md#73-the-watcher-and-reload-path)
  and [REPL lifecycle §1.2–§1.3](../../design/int/repl-lifecycle.md#12-poll-and-reload).

**Basis.** `63605970` plus the working tree.

- `git diff -- src` has sha256 `f274465e…df51836`. It is byte-identical to
  dev's post-fix snapshot, `.local/s122-quiescent-rebuild-src-post-diff.patch`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- `git diff -- crates` has sha256 `4d71dc47…576746`. It is comment-only, in
  four `cranelisp-typecheck` files. `cranelisp-types` equals HEAD.
- The test blobs are `tests/repl_persist.rs` `d10009b6…` and
  `tests/repl_watch.rs` `47ab51bd…`. `Cargo.lock` is `f1532968…`.
  `repl_persist.rs` is the blob on which `test` observed the FQR REDs.
- QA built with the debug profile and default features (no `agent`), with no
  `CRANELISP_*` variables set. Nextest's link-prerequisite setup script
  relinked `target/debug/cranelisp`, so the binary QA's run exercised is <!-- doc-check: literal reason="Build output path named on purpose" -->
  `b68a0e8a…db4560`. The same sources were unchanged after the run.

**Judgment (this correction).**

- **Adequate.** `review`(src) found no blocking finding
  (`.local/s122-quiescent-rebuild-review-result.md`). Its dispositions are <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  [below](#review-src-dispositions). No source change follows from them in
  this wave.
- **Two items go to the user and do not block this correction:**
  - R1, the startup-degraded entry. It is a spec question, and it fails
    closed.
  - ACT-1013, a module cycle closed by a reload, which is new defect intake.
- **ACT-1012 is closed** ([record below](#act-1012--omitted-import-kept-closed)).
- **P13 (qualified dependents) is corrected.**
- **ACT-1007's closure stands, now on the rebuild.**
- **Q7 reload demand replay is retired**
  ([Q7](#q7-reload-demand-replay--retired-2026-09-29)).
- **Public API: +0/−0 on all seven baselines.** Nothing is returned to the
  user.

### Executed evidence

| Evidence | Result | Class |
|---|---|---|
| C2 `persist_import_omitted_by_save_is_not_in_scope_or_rewritten` | RED on binary `302ede61…b148` (QA) on exactly its three cell legs. GREEN in dev's run and in QA's fresh run | Acceptance: §14.2 step 2, §15.1 |
| C3 `persist_import_kept_by_save_stays_in_scope_and_is_written_once_control` | GREEN before and after | Acceptance control |
| FQR-1 `watch_qualified_caller_fails_on_removed_callee_until_it_is_restored`, FQR-2 `watch_qualified_type_dependent_locked_until_its_module_compiles` | RED on the pre-fix snapshot `ee1d2938` (test) at the predicted legs, with the RM-2 and FL-3 controls GREEN. GREEN in dev's run and in QA's fresh run | Acceptance: §14.2 step 4, §14.5 item 5, §14.6 |
| RM-1 to RM-5 | Their recorded REDs stand (RM-3 and RM-4 at `2408e889…b510`; RM-5 at `ac42cb28…6ed2`, legs 3, 4 and 8). All GREEN on the rebuild, including RM-5 leg 8 | Acceptance: §14.2 step 2, §14.5 item 5, §15.1 |
| QA fresh run: `repl_persist`, `repl_watch`, `repl_persist_redefine`, `repl_mod_devloop` | 101 of 101 passed. The run includes FL-1 to FL-3, M1, the §14.8 cells with RB-5, the `repl_watch` generic-demand pair, and the T1 and `/mod` fences | Acceptance for the cells above; safety fences for the rest |
| Dev's e2e set: the four binaries above plus `repl_watch`, `repl_persist_race`, `cache`, `repl_redefinition`, `repl_lifecycle` and `impl_redefinition_dispatch` | 260 of 260 | Safety fences. `cache` covers the QR, LD and restored-rewrite cells |
| RB-5 under `--stress-count 15` | 15 of 15 (dev) | Safety fence: scheduler code changed |
| Full suite (dev), `.local/s122-src-full-nextest.txt` | 6371 run: 6370 passed, 1 skipped, 1 failed. The failure is the document gate. The source is byte-identical since that run, so QA reused it | Release evidence | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| `public_api_relocations` | 3 of 3 (dev). The canonical generator ran: all seven baselines +0/−0 | Maintenance check |
| Module rows (dev), listed below | Two plan rows went RED on the pre-fix source, then GREEN. Rows with no pre-fix seam were each proven by a planted fault (M1–M7), then reverted | Module evidence |
| QA probe, `.local/s122-quiescent-rebuild-final-qa-scratch/p1/` | §14.5 item 2, below | Diagnostic observer | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Module rows.**

- `src/session_v4/lifecycle.rs`:
  - `reload_plan_selects_recorded_edge_dependents_transitively` and
    `reload_plan_orders_qualified_dependent_after_its_dependency`: RED first;
  - `reload_plan_selects_a_failed_dependent_through_its_reference`.
- `src/session_v4/persistence_tests.rs`:
  - `rebuild_prologue_establishes_exactly_what_the_saved_source_keeps`;
  - `rebuild_omitting_a_function_leaves_it_absent_with_its_owner_pooled`;
  - `rebuild_recomputes_the_prelude_fallback_from_the_saved_source`;
  - `rebuild_naming_an_omitted_function_fails_unresolved_and_locks` and
    `rebuild_naming_an_omitted_import_fails_unresolved_and_locks`;
  - `rebuild_from_an_empty_source_leaves_an_empty_table`;
  - `rebuild_resumed_after_a_dependency_gap_still_omits_the_function`;
  - `established_reference_survives_failures_and_drops_on_success`;
  - `repeated_rebuilds_reuse_got_slots_while_increments_retire_theirs`;
  - `order_check_rebuilds_a_new_qualified_caller_after_its_callee`;
  - the lock row for each caller: `watcher_plan_locks_a_failed_dependent` and
    `mod_recompile_failure_locks_the_module`;
  - `reload_replaces_declaration_records_and_failed_reload_clears_them`.
- `src/redefine.rs`: `t1_reload_tests::t1_rooted_plan_locks_a_failed_dependent`.

**§14.5 item 2, introspection of a failed module.** The unit row
`reload_replaces_declaration_records_and_failed_reload_clears_them` shows
that a failed rebuild leaves no record of the displaced declarations.

QA's probe used a `lib.cl` holding `T`, `a` and `b`, and a `user.cl` whose only
reference is `(lib/b)`. Before the save, `/sig lib/b` and `/info lib/T`
answered. A save keeping `a`, omitting `b` and `T`, and adding an ill-typed `c`
had these results:

- `[errors: lib.cl]` and `[errors: user.cl]` were reported.
- `/sig` of `lib/a`, `lib/b` and `lib/c`, and `/info lib/T`, each reported an
  unknown symbol.
- Evaluation was blocked.
- `user.cl` was unchanged.

The residual that §14.5's band carried is therefore closed. No e2e cell is
allocated: the only composition the unit leaves open is `/sig`'s read, which
goes through the canonical candidate query.

**`/mod` behaviour.** Recompiling a cache-installed module with `/mod` now
also rebuilds its dependents and reports every failed module. This follows
from the plan invariant, because a rebuild reuses slot indices. It is not a
semantic carry. REPL §3 is silent on it, and `repl_mod_devloop` stays GREEN.

**Structural closures.** These leads are structural consequences of the fresh
table, so they get no rows:

- `install_fresh_generation` is reachable only from `reload_module`, which only
  the plan executor calls. Recovery, placeholder dispatch and REPL increments
  therefore cannot reset a module.
- No removal or withdrawal list exists. The earlier leads (a withdrawn export,
  and stale `export`, `platform` or `mod` records) therefore have no
  mechanism left to be wrong in.

### Review (src) dispositions

The probes are in `.local/s122-quiescent-rebuild-final-qa-scratch/`, on <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
binary `b68a0e8a…db4560`.

- **R1 — a dependency's rebuild locks a startup-degraded entry: a spec
  question for the user.**
  - **Observed (`p2`).** `user.cl` imports `lib`, and its `bad` failed at
    startup. After a save of `lib.cl`, `user` reports `[errors: user.cl]`,
    and `(defn bad [] 1)` is refused with the failed-source lock message.
    `user.cl` stays byte-identical.
  - **Control (`p2c`).** It differs only in having no `lib.cl` save. The same
    turn is accepted, and it repairs the file.
  - **The two readings.**
    - §15.2.3 keeps the entry's definition turns open for repair at the
      prompt.
    - §14.2 step 4 recompiles the entry as a dependent, and §14.5 item 5 locks
      it when it fails.

    The two readings permit materially different observables, so QA encodes
    neither. `spec` frames the question for the user.
  - **Consequence.** It fails closed. No authored source is lost, and a
    compiling save of the entry releases it. What is lost is the at-prompt
    repair route.
  - **Age.** Review read in source that the watcher route predates this
    visit (the S122 lock). This change adds the `/mod`, T1 and T2 routes,
    which the slot-reuse invariant requires.
  - **Why a repair admission alone is unsafe.** The failed rebuild has
    already discarded recovery's committed forms. A repair admission without
    a matching design would therefore regenerate the file without them.
- **A2 — the order check stops when its set recurs: reachable only through a
  forbidden cycle.**
  - **Observed (`p3`).** A save closing a qualified-reference cycle between
    two loaded modules is accepted. Both modules compile, so by source reading
    the stop is reached.
  - **Values stay correct.** The cyclic modules rebuild from unchanged
    source with the same slot layout.
  - **Routing.** The spec violation is new intake:
    [ACT-1013](#act-1013--every-publication-closing-a-qualified-cycle-is-refused-closed).
    Its resolution decides what the stop does.
- **A1 — a fallible reset sits before pooling (`dev`, advisory).**
  - The `Err` is precluded, as review traced, so this is not an evidence gap.
  - It rides the next `src/` visit, and needs no re-review of this wave.
- **A3 — the §7.3.4 Increments row is unrealized.** QA accepts the structural
  grade as its evidence: review's grep, and QA's reading above. `design`(int)
  rewords the row to cite that grade.

### Residuals

None blocks this correction. None is a new approved carry.

- **Plan invariant: asserted with a named falsifier**
  ([§7.3.3](../../design/int/session-transaction.md#733-slot-reuse-and-the-plan-invariant)).
  The falsifier: after a completed plan, evaluation reaches code in a module
  that references a rebuilt module's GOT and was neither rebuilt after it nor
  locked. Its sources are:
  - an inline-`mod` REPL module with no mapped file (unmeasured);
  - a cycle between two compiling modules, where the order check stops at a
    recurring root set. The cycle is reachable (ACT-1013). The falsifier was
    not observed, because a same-source rebuild keeps its layout;
  - a failing save that adds a new qualified reference to an already failing
    module. It is released only by its own next save.
- **Accepted by design:** pool growth of one table's owners per rebuild, and
  stale `/search` rows for a failed module.
- **Trait interface change on reload.** It is now admitted (arch §5.2), and no
  cell observes it. Dependents are selected by the evidenced edge predicate.
  Falsifier: after a saved change to a trait's methods, a dependent `impl`
  or call dispatches through the old interface without a notification. The
  §18.6 line is with `spec`.
- **Cache-restored qualified dependent.** Falsifier: after `run_again`, an
  FQR-1 save leaves `user` updated or unlocked. It is unmeasured; LD-3 and
  LD-8 show that restored tables keep their lookup dependencies.
- **A kept import across a dependency gap.** Falsifier: a whole-source reload
  that takes a gap regenerates a kept import twice. It is unmeasured; C3
  takes no gap.
- **Carried from generic removal, unmeasured:**
  - a restart while an importer is locked holding a dangling link.
    Falsifier: `run_again` after RM-5's first save panics or restores `(call)`
    giving 5;
  - stale instance reuse through `already_installed` when a removed template
    is added back.
- **Separate open defects:** ACT-1011 (startup-failed dependency cascade) and
  ACT-1010 M2. The rebuild does not touch the startup-recovery path.
- **Over-selection:** a stale lookup dependency may recompile a module that no
  longer references the changed one. §14.2 permits it.

### Mechanical items at the next commit

These are comment-only items in `test` notation, handed off once through the
coordinator. Loci keep the seam where each defect lived; the prose after the
token names what to read today.

- **RM-1, RM-2** (`src/worker.rs::finish_prepared_commit`), **RM-3, RM-5**
  (`crates/cranelisp-types/src/module.rs::plan_staged_publication`):
  - add `fixed=S122/<sha>`;
  - put RM-1 to RM-3's "DEFECT (open)" prose in the past tense;
  - after each token, add "— fixed by the whole-file rebuild
    (design/int/session-transaction.md §7.3.1)".
- **RM-4** (its `refuse_removed_referers` locus in `src/worker.rs`):
  - add `fixed=S122/<sha>` and past-tense prose;
  - keep the token, because the refusal was raised there;
  - after it, add "— retired with the removal list; the whole-file rebuild
    (design/int/session-transaction.md §7.3.1) has no referer scan".

  This withdraws the earlier direction to move the token to
  `prior_definitions`, which is also retired.
- **RM-5 prose:** "The omitted import this save leaves behind is ACT-1012's"
  becomes past tense ("was ACT-1012's").
- **C2** (`src/process_form/form_dispatch.rs::record_imports_on_symbol_table`):
  - add `fixed=S122/<sha>` and past-tense prose;
  - keep the token, because the writer appended without a reset;
  - replace "provisional until design places the mechanism" with "— the
    whole-source reload appended to the prior table's record and never reset
    it; fixed by the whole-file rebuild's fresh table
    (design/int/session-transaction.md §7.3.1)".

  This supersedes the earlier `run_cluster_prologue` direction.
- **Optional:** the `repl_watch` generic-demand pair's `// spec:` lines can
  cite `design/int/session-transaction.md §7.3` in place of
  `design/int/s122-closure.md §2`.
- **Prior sections still apply:** M1 (`fixed=`, past tense).

### ACT-1007 — removed definition stays live (closed)

- **Requirement.** REPL §14.2 step 2: a function that the saved file no longer
  defines is neither callable nor persisted (§15.1).
- **Faces observed.**
  - Concrete functions: RM-1 and RM-2.
  - **G1:** a generic omitted by a save stayed callable and was written back.
  - **G2:** a save omitting a generic caller together with its callee was
    refused and locked.

  Probes are in `.local/s122-reload-cleanup-final-qa-scratch/`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Mechanism.** A reload merged into the module's live table, so an omitted
  definition stayed unless an enumerated removal retired it. The interim
  removal list could not retire a template, because `plan_staged_publication`
  refused an absent template. Its referer scan also read the surviving
  generic's callees.
- **Resolution.** The whole-file rebuild (the user's ruling, 2026-09-29) makes
  the saved source the whole namespace, and it has no removal list. The
  interim template widening was reverted to HEAD.
- **Evidence.** RM-1 to RM-5 went RED, then GREEN, and are GREEN on the
  rebuild (executed evidence above).

### ACT-1012 — omitted import kept (closed)

- **Requirement.** REPL §14.2 steps 2–3 and §15.1: a successful reload whose
  saved source omits an `import` leaves the name out of scope, and
  regeneration does not write the import back.
- **Observation.** RM-5 leg 8 wrote a removed import back, and the next start
  failed with `'id' not found in module 'lib'`. The controls, on binary
  `302ede61…b148`:
  - **C1**, a concrete sibling, differed only in genericity and behaved the
    same way.
  - **C2** had no removal and no failure. `/imports` still listed `id`, a bare
    `(id 5)` gave 5, and the import was written back.
  - **C3** kept the import, which was written once.

  The defect was independent of generic removal.
- **Mechanism.** `record_imports_on_symbol_table` appended to the live table,
  and a whole-source reload reset neither the record nor the private
  candidates and alias keys.
- **Resolution.** The rebuild's fresh table and its reset of state outside
  the table (import-alias and submodule-alias keys). There is no public API
  change.
- **Evidence.**
  - C2 went RED, then GREEN. C3 and RM-5 are GREEN.
  - Module rows: the prologue row (each import once, then none, with the alias
    keys gone), and the omitted-import unresolved-and-locks row.
  - A failed attempt keeps its edges through the established reference
    (`established_reference_survives_failures_and_drops_on_success` and
    `reload_plan_selects_a_failed_dependent_through_its_reference`).

  QA deleted ACT-1012; this subsection is its record.

## Reload basket — final adequacy (2026-09-29)

**Authority.**

- REPL §3.9 "Target module", with the user's rulings:
  - `/mod` uses the language's module-name resolution and shares its code;
  - `/mod` loads a module on the switch;
  - `/mod` never creates a module.
- REPL §8 Scenario 7, §14.2 step 4, §14.3, §14.6 and §15.2.3.
- Spec §8.5.4 edge 6, §8.8 and §8.10.2.
- Design:
  - [int §6.11](../../design/int/int.md#611-module-cycles-at-publication) and
    [§8.5.1](../../design/int/int.md#851-mod-target);
  - [REPL lifecycle §1.2, §1.2.1 and §1.3.1](../../design/int/repl-lifecycle.md#12-poll-and-reload);
  - [session transaction §7.3.1–§7.3.3](../../design/int/session-transaction.md#73-the-watcher-and-reload-path).
- The user directs continuing corrections and authorizes no carry.

**Basis.**

- **Source.** `e4062202` plus the working tree.
  - `git diff e4062202 -- src crates stdlib Cargo.lock Cargo.toml` has sha256
    `64198911…b47788`. Review inspected this hash, and the full run and QA's
    basket ran on it.
  - `Cargo.lock` is `f1532968`.
- **Test blobs.** They are unchanged since `test` ran them:
  - `repl_lifecycle.rs` `9c30fc8a`, `repl_persist.rs` `1eb78eb2`,
    `spec_08_modules.rs` `33857992`;
  - `repl_introspection.rs` `970dc63a`, `search.rs` `73f5510f`;
  - `repl_watch.rs` `f97f67d2`, `repl_mod_devloop.rs` `f6aa2f78`.
- **Binary.** QA's basket relinked `target/debug/cranelisp` to `8f61aa88…2b3d`. <!-- doc-check: literal reason="Build output path named on purpose" -->
  It is a debug build with default features. No `CRANELISP_*` variable was
  set.
- **Pre-fix build.** `git archive e4062202` was built in
  `.local/s122-reload-basket-final-qa-scratch/prefix-e4062202/`, giving binary <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `893bc444…83c1`. It serves the probes below and the RED observation of the
  two corrected-face cells.

**Judgment.**

- **Adequate for the delivered change set. QA recommends release as a
  checkpoint.**
  - `review`(src) found no blocking finding
    (`.local/s122-reload-basket-review-result.md`). Its one required item was <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
    the prelude-fallback deviation, which `design`(int) ratified
    (`.local/s122-reload-basket-design-final-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - Public API is +0/−0 on all eight baselines.
  - No regression was found by this basket. Corrected on 2026-09-30: the
    change breaks the reload of a prelude helper that carries the null-import
    opt-out ([PD-2c](#reload-tails-and-the-ruled-prelude-dependency--readiness-2026-09-30)).
- **ACT-1010 is closed** ([record below](#act-1010--mod-target-module-closed)).
- **ACT-1011 and ACT-1013 stay open.** Their filed faces are corrected. Two
  gaps remain:
  - a corrected face in each has no permanent repro yet (`c-new`, `incr`);
  - each has a demonstrated face that is not corrected, found when QA ran the
    design's residual falsifiers.
- **New intake:**
  [ACT-1014](#act-1014--the-implicit-prelude-import-as-a-dependency-closed).
  It is a divergence that predates this change.

### Executed evidence

| Evidence | Result | Class |
|---|---|---|
| 7 REDs: NAV-1, NAV-2, pair A, pair B, ACT-1011, ACT-1013 reload, ACT-1013 fresh load | RED at base (dev `red-baseline.log`: 19 run, exactly these 7 failed). GREEN after (`red-after-1.log`). Earlier: 10 of 10 repeats (`test`) | Acceptance: §3.9, §8 Scenario 7, §14.2 step 4, §14.6, §8.5.4 edge 6 |
| Controls: pairs A and B, ACT-1011 in-session, acyclic reload, REPL `import` cycle, the `--run` cycle cells | GREEN before and after | Acceptance controls; the `import` cycle and `--run` cells are safety fences |
| NAV-3 (six repaired `/mod` fixtures) and the R1 pair | GREEN before and after | Maintenance checks; R1 is acceptance for §15.2.3 |
| `repl_watch` prelude-dependency cells (4, including `watch_recompiles_changed_module_eagerly`) | Failed on the literal design (dev `full-nextest.log`); GREEN on the ratified rule | Acceptance for the prelude reach rule. They supply its detection proof, so no extra cell is allocated |
| Full suite (dev, `full-nextest-2.log`) | 6407 passed, 1 skipped, on the final source hash | Release evidence |
| QA basket: `cranelisp` unit tier plus `repl_watch`, `repl_lifecycle`, `repl_persist`, `spec_08_modules`, `repl_mod_devloop`, `repl_introspection` and `search` | 536 of 536, run twice (`.local/s122-reload-basket-final-qa-scratch/basket.log`) | Acceptance, on the relinked binary | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Module rows (dev) | Each proven by a planted fault that turned it RED (`plants*.log`). The first `cycle-check-absent` plant did not apply; its rerun (`plants-cycle.log`) turned both rows RED | Module evidence |
| Public API (dev), `public_api_relocations` | +0/−0 on eight baselines | Maintenance check |
| QA probes: pre-fix build versus delivered binary | Below | Diagnostic observer |

### Attribution

- **NAV-1, NAV-2 and the alias cell: `silent-accept`, confirmed.**
  - Mechanism: `handle_mod` → `set_current_module` → `ensure_module_exists`
    created a blank table for any unloaded name.
  - Proof: the "blank table" plant turns its row RED.
- **Pair A: `wrong-scope-lookup`, confirmed.** The target was read as an
  absolute path. The "absolute name" plant turns its row RED.
- **ACT-1011: `enumeration-miss`, confirmed.** The reload edge graph held no
  edge for a module that failed at startup. The plant "the graph does not read
  failure dependencies" turns the plan row RED.
- **ACT-1013 reload: `silent-accept`, confirmed.** No cycle check ran at
  publication. The "check absent" plant turns the increment and plan rows RED.
- **ACT-1013 fresh load: re-classed from `mode-divergence` to
  `error-swallow`.**
  - The design's scheduler trace shows the startup attempt raising the cycle.
    Recovery kept the tables that never compiled, so the degraded re-drive's
    `InmemIncomplete` replaced the cycle error.
  - The "no purge" plant turns the fresh-load row RED.
  - The earlier locus named only the face's emission site. Moving it to the
    placed mechanism is attribution, not a post-fix move.

### Probes of the named residuals and the new faces

All probes are in `.local/s122-reload-basket-final-qa-scratch/probe.py`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
Each ran on both binaries.

| Case | Pre-fix `893bc444` | Delivered `8f61aa88` | Disposition |
|---|---|---|---|
| `incr`: `/mod a`, `(defn h [] (b/g))` while `b` calls `a/f` | Accepted; `a.cl` holds `h` | Refused naming `a -> b -> a`; `a.cl` has no `h`; `(defn k [] 2)` accepted | Corrected. Cell T1 |
| `c-new`: a save adds `(import [c [x]])` while `c` fails; then `c.cl` is fixed | Only `[updated: c.cl]`; `user` refused | `[updated: c.cl]` and `[updated: user.cl]`; `(g)` gives 9 | Corrected. Cell T2 |
| `macro`: `/mod a`, `(defmacro m [] (let [v (b/g)] `1))` while `b` calls `a/f` | Accepted; later turns accepted | Accepted and written to `a.cl`. `(m)` and every later increment in `a` are refused as a cycle. A restart fails with the cycle. Control `macro-control` accepts every turn | int §6.11 residual, now **demonstrated**. RED T3 |
| `qual-own`: at startup `lib` calls `(base/b)` with the wrong arity; then `base` is fixed | Only `[updated: base.cl]`; `lib` and `user` refused | Same | REPL lifecycle §1.2.1 residual, now **demonstrated** |
| `qual-own-control`: the same, through `(import [base [b]])` | Same | Same | **The residual is broader than named**: the startup purge also removes the attempt's `import` edges. RED twin T4 |
| `prelude-type`: a prelude save adds `(import [x [one]])`, where `x` uses the prelude's type `P` | Accepted; `(x/get (P 4))` gives 4 | Same; the restart (`prelude-type-restart`) is refused with `unknown type P` | Review R1's point, now **demonstrated**. It predates this change. [ACT-1014](#act-1014--the-implicit-prelude-import-as-a-dependency-closed), RED T5 |

### Allocation to `test`: one visit

Each cell carries `// spec:`. Every `// defect:` line uses `found=S122
owner=/dev`.

- **T1, `incr`** (ACT-1013). Spec §8.5.4 edge 6 and REPL §15.1.
  - Turns: `probe.py` `incr`.
  - Legs:
    - the turn is refused, naming `a -> b -> a`;
    - `(defn k [] 2)` is accepted;
    - `(run)` in `user` gives 1;
    - `a.cl` at exit holds `k` and no `h`.
  - Tag: `class=silent-accept
    locus=src/worker.rs::prepare_cluster_commit_with_demands`, with
    `fixed=S122/<sha>` at commit.
- **T2, `c-new`** (ACT-1011). REPL §14.2 step 4 and §14.6.
  - Turns: `probe.py` `c-new`.
  - Legs:
    - after the fix of `c.cl`, `[updated: user.cl]` is reported;
    - `(g)` gives 9;
    - `(defn k [] 2)` is accepted;
    - `user.cl` at exit holds `(import [c [x]])` exactly once.
  - Tag: `class=enumeration-miss
    locus=src/session_v4/lifecycle.rs::reload_edge_graph`, with `fixed=` at
    commit.
- **T1 and T2 are post-fix cells.** Observe each RED against the pre-fix
  binary before recording it as a repro:
  - run the already-built test binary (`target/debug/deps/repl_persist-*
    --exact <cell>`) with `CARGO_TARGET_DIR` set to
    `.local/s122-reload-basket-final-qa-scratch/prefix-e4062202/target`, which <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
    the harness's `binary_path` reads;
  - do not run nextest with that variable set, because it would rebuild there;
  - the RED must fail on the legs the probe shows, and the cell must pass on
    the delivered binary.
- **T3, the macro clause** (ACT-1013). Spec §8.5.4 edge 6.
  - Turns: `probe.py` `macro`.
  - Legs:
    - the `defmacro` turn is refused, naming `a -> b -> a`;
    - `(defn k [] 2)` is accepted;
    - `a.cl` at exit has no `defmacro m`.
  - Control (`macro-control`): `(m)` gives 1 and `k` is accepted.
  - Tag: `class=silent-accept
    locus=src/process_form/macro_clause.rs::compile_macro_checkpoint` —
    provisional: a clause published at its checkpoint is not cycle-checked.
- **T4, the own-source twin** (ACT-1011). REPL §14.2 step 4.
  - Two REDs, one per edge kind (`qual-own`, `qual-own-control`).
  - Legs, after the save of `base.cl`:
    - `[updated: lib.cl]` and `[updated: user.cl]` are reported;
    - `(g)` and `(lib/f)` each give 7.
  - The filed ACT-1011 cell, a cascade failure, is the sibling control.
  - Tag: `class=enumeration-miss
    locus=src/session_v4/lifecycle.rs::recover_startup_failure` —
    provisional: the startup purge drops the attempt's `import` edges, and an
    own-source failure records no failure dependency.
  - The twin refutes a fix that restores only the `import` edge.
- **T5, prelude-dependency parity** (ACT-1014). The cell must be independent
  of the reading until `spec` returns one.
  - The session evaluates `(x/get (P 4))` after the prelude save.
  - A restart on the saved files evaluates it again.
  - Assert that both give 4, or both are refused.
  - Tag: `class=mode-divergence
    locus=src/session_v4/lifecycle.rs::reload_plan` — unattributed.
- **Comment-only, on the seven REDs, at commit.**
  - Strip the "DEFECT (open)" framing, and add `fixed=S122/<sha>`.
  - The prose after each token:
    - **NAV-1, NAV-2 and the alias cell:** "— handle_mod created a blank table
      for any unloaded name (set_current_module → ensure_module_exists); fixed
      by target resolution with load on switch (design/int/int.md §8.5.1)".
      The alias cell keeps its closing clause.
    - **Pair A:** "— the target was read as an absolute path; fixed by
      resolving through the active module's declared children
      (design/int/int.md §8.5.1)".
    - **ACT-1011 cell:** "— the reload plan's edge graph held no edge for a
      module that failed at startup; fixed by failure dependencies
      (design/int/repl-lifecycle.md §1.2.1)".
    - **ACT-1013 reload:** "— no cycle check ran at publication, and the
      order check stopped silently when its set recurred; fixed by the
      publication cycle check (design/int/int.md §6.11)".
    - **ACT-1013 fresh load:** `class=error-swallow
      locus=src/session_v4/lifecycle.rs::recover_startup_failure` "— the
      startup attempt raised the cycle; recovery kept the never-compiled
      tables, so the re-drive's incomplete-codegen error replaced it; fixed by
      the startup reset's purge (design/int/repl-lifecycle.md §1.3.1)".

### Handoffs for the continuing correction (no carry)

- **`design`(int), after T3–T4:**
  - place the cycle check for a macro clause published at its checkpoint;
  - place an edge source that survives the startup purge for an own-source
    failure;
  - correct the §1.2.1 residual text, which currently names only the
    qualified case.
- **`spec`:** frame ACT-1014's §8.8.1/§8.8.2 question for the user.
- **`dev`, at its next touch (review advisories, not evidence gaps):**
  - A1–A3;
  - the dead `prelude_fallback` parameter of
    `cache::dependency_record::reload_edges`.

### Residuals

Each is named with its falsifier. None is a blanket carry.

- **`/mod` dotted and lib-directory targets.** No cell exists; the shared
  resolver is evidenced for `import`. Falsifier: `/mod lib.inner`, with
  `lib/inner.cl` present and not loaded, reports the module unknown.
- **A `(mod y)` entered at a later REPL turn** stays with ACT-0995.
- **The purge's refusal (review A1).** It is precluded today, and the grade is
  asserted. Falsifier: a purge refusal that replaces a dependency's load error
  in an eval.
- **An observation not assessed against the spec.** With a module in error at
  `/quit`, the REPL sometimes exits 1 and writes a `user.cl:1:1: error:` line
  to stderr (`c-new` on the pre-fix build; `prelude-type-restart`). It is
  unchanged by this change. It needs a spec check before any intake.

### ACT-1010 — `/mod` target module (closed)

- **Requirement.** REPL §3.9 and §8 Scenario 7. `/mod` switches only to an
  existing module, resolved by the language's module-name resolution, and
  loads one that is not yet loaded. An unknown name is an error, and nothing
  is created.
- **Faces:**
  - M1: a `/mod` definition overwrote a dependency that failed at startup;
  - M2: it overwrote a never-loaded file;
  - NAV-1: an unknown name created a module;
  - A: a declared submodule lost to a root module;
  - B: an import alias created a module.
- **Resolution:**
  - the module lock, since superseded by the session lock
    ([REPL lifecycle §1.3.1](../../design/int/repl-lifecycle.md#131-session-lock));
  - [int §8.5.1](../../design/int/int.md#851-mod-target): shared
    bare-name resolution, load through the language's dependency path, and
    no creation.
- **Evidence:**
  - M1, NAV-1, NAV-2, A and B went RED, then GREEN;
  - the controls and NAV-3 stayed GREEN;
  - the four `handle_mod` module rows are plant-proven.

  QA deleted ACT-1010; this subsection is its record.

### `/mod` navigation (NAV-1–NAV-3)

| Row | Cell(s) | Class | State |
|---|---|---|---|
| NAV-1 | `repl_lifecycle::mod_unknown_module_neg_not_created_and_active_module_unchanged` | Acceptance | GREEN, after RED |
| NAV-2 | `repl_lifecycle::mod_unloaded_module_is_loaded_and_its_file_kept` | Acceptance | GREEN, after RED |
| NAV-3 | The six repaired `/mod` cells (`math`, `scratch`, `mymod` and the root `sibling`), which load their target before `/mod` | Maintenance | GREEN throughout |
| A | `repl_lifecycle::mod_bare_name_resolves_declared_submodule_over_root_module`; control `…_root_module_without_declared_submodule_control` | Acceptance | GREEN, after RED; control GREEN |
| B | `repl_lifecycle::mod_import_alias_neg_not_a_module_name`; control `mod_module_name_of_aliased_import_switches_to_it_control` | Acceptance | GREEN, after RED; control GREEN |
| R1 | `repl_persist::persist_dependency_change_locks_startup_degraded_entry_until_its_save_compiles`; control `persist_startup_degraded_entry_repairs_at_prompt_without_dependency_change_control` | Acceptance for §15.2.3 | GREEN |

## Reload tails and the ruled prelude dependency — readiness (2026-09-30)

**Authority.**

- Spec §8.8.1, §8.8.2 and §8.10.1 as ruled on 2026-09-30 (reading A of
  `.local/s122-prelude-spec-result.md`, recorded in <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/s122-prelude-ruling-spec-result.md`): <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - the implicit prelude import is a dependency on `prelude`;
  - a module the prelude reaches, directly or transitively, whose source does
    not reference `prelude` forms a cycle, rejected under §8.10.2;
  - reach creates no exception, and use of prelude names is irrelevant;
  - `(import [prelude []])` suppresses the implicit import and loads nothing
    (§8.3.7), so the opted-out module is not on a cycle.
- Spec §8.5.4 edge 6, and REPL §14.2 step 4 and §14.6.
- The parity of REPL, `--run` and `--link`, which the root memory requires.
- The retired reach exception, which REPL lifecycle §1.2 recorded and
  `cache::dependency_record` realised, is removed:
  [int §6.12](../../design/int/int.md#612-the-implicit-prelude-dependency)
  is the current design.

**Status.** Realised; the outcome is the
[final adequacy](#reload-tails-and-the-prelude-dependency--final-adequacy-2026-09-30)
below. The "Delivered today" column records the build before the correction.

**Basis.** `e4062202` plus the working tree. The source-diff hash is
`641989110118…`, unchanged since the reload-tails visit. `repl_persist.rs` is
`3bef5bfc`. The delivered binary is `b3015064…`; the pre-fix binary is
`893bc444…`.

### Recorded evidence

- **T1 and T2 are proven repros.** The coordinator ran the built test binary
  against the pre-fix target (`.local/s122-reload-tails-test-scratch/`): <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  - `prefix-t1.log`: T1 fails exactly the two allocated legs; the transcript
    shows `a/h ; defn` accepted and `a.cl` holding `h`;
  - `prefix-t2.log`: T2 fails exactly the three allocated legs (only
    `[updated: c.cl]`; `(g)` refused; `k` refused); the import-once leg holds.
  - Both pass on the delivered binary (`delivered-1.log`, the full binary run,
    and 5 of 5 repeats).
  - Limit: the logs do not print the binary path. The pre-fix identity rests on
    the coordinator's record and on the `a/h ; defn` face, which only the
    pre-fix build produces.
- **T3, T4 (two twins) and T5 are committed-pending REDs.** Each fails only on
  its allocated legs, 20 of 20, on the delivered binary.

### T3 and T4 — unchanged conditions

- **T3** (ACT-1013, macro checkpoint): the conditions and control stand. The
  prelude ruling does not touch them.
- **T4** (ACT-1011, own-source startup failure): the twin conditions stand.
  The correction changes the reload edge predicate, as the prelude rule does,
  so one `design`(int) pass places both.

### Prelude dependency conditions

Probes on both binaries are in `.local/s122-prelude-ruling-qa-scratch/` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
(`probe.py`, `delivered.log`, `prefix.log`). They are diagnostic observers.
In every case `prelude.cl` is `(export [primitives [*]])` plus
`(import [x [one]])`. The negative `x.cl` is `(defn one [] 3)`: it has no
prelude reference and uses no prelude name. The control adds only
`(import [prelude []])`.

| ID | Condition | Modes | Delivered today | Class |
|---|---|---|---|---|
| PD-1 | The negative is rejected as a circular dependency naming `prelude` and `x`; evaluation is refused | `--run`, `--link`, REPL startup | Accepted; runs to 3 | Acceptance, §8.8.1, §8.10.2 |
| PD-1c | The control runs; `(x/one)` gives 3 | Same | Passes | Acceptance control |
| PD-2 | Starting without the prelude's import, a save of `prelude.cl` adding it is refused naming the cycle; a restart on the saved files reports the same cycle | REPL reload | Accepted; `[updated:]` for all three files | Acceptance, §8.8.1 with parity |
| PD-2c | The control's save reports `[updated: prelude.cl]`; `(x/one)` gives 3; a restart agrees | REPL reload | **Fails**: `[errors: prelude.cl] … 'one' not found in module 'x'`; evaluation blocked. A save of `x.cl` alone fails the same way. The pre-fix binary passes both | Acceptance; the regression below |
| PD-3 | `/mod prelude` then `(import [x [one]])` is refused naming the cycle; `prelude.cl` at exit has no import of `x`; `(x/one)` in `user` still gives 3 | REPL increment | Accepted | Acceptance, §8.8.1 |
| PD-3c | The control's turn is accepted and written once | REPL increment | Passes | Acceptance control |

- **Why every mode.** Each mode reaches the rule at a different seam:
  - fresh load: the implicit import is not a scheduled dependency;
  - reload: `add_prelude_fallback_edges` omits the edge;
  - increment: `publication_cycle` does not walk fallback edges.

  A correction at one seam leaves the others accepting. `--link` shares
  `--run`'s fresh load, so PD-1 adds it only for parity (`tests/AGENTS.md`).
- **T5 keeps its reading-independent parity legs.** After the correction both
  paths refuse. PD-2 owns the cycle diagnostic, which T5 does not assert.
- **Not allocated:**
  - null-import semantics, which the §8.3.7 cells already cover;
  - the transitive case (prelude → `a` → `x`) and a save of `x.cl` that drops
    its opt-out. Both are module rows for `dev`; no mode reaches them through
    a separate seam.

### Regression — the null-import opt-out breaks reload (PD-2c)

- **Face.** The delivered working tree fails the reload of a plan that holds
  the prelude and a helper carrying `(import [prelude []])`. A restart of the
  same files runs. This is the stdlib's own convention.
- **Controls.** The twin without the null import reloads. The pre-fix binary
  `893bc444` reloads both. The null import is the discriminating line, and the
  S122 working tree introduced the failure.
- **Mechanism: a hypothesis.** The null import is recorded in `table.imports`
  (`process_form::form_dispatch::record_imports_on_symbol_table`).
  `reload_edges` reads it as the edge `x → prelude`, and REPL lifecycle §1.2
  keeps a module's explicit reference to the prelude as an edge. `prelude` and
  `x` then form one component, whose lexical order rebuilds `prelude` first.
  - Class: `enumeration-miss`, provisional, at
    `src/cache/dependency_record.rs::reload_edges`.
  - Refuter: with the null-import edge absent from the reload graph, the
    control's save still fails.
  - Authority: §8.3.7 and the ruled §8.8.1 example make the null import no
    dependency, so it cannot close a cycle.
- **Coverage attribution.** The reload basket's four prelude-dependency cells
  used helpers without a prelude reference only. The helper's prelude
  relationship {implicit, null import} was not enumerated as a variant, so no
  cell could see this.
- **Filed** as face B of
  [ACT-1014](#act-1014--the-implicit-prelude-import-as-a-dependency-closed).

### Fixtures that relied on an implicit cyclic prelude

These are maintenance checks. Repair the setup with the null import; do not
weaken an assertion. The census scanned `tests/*.rs` prelude literals, `.prelude`
constants and helpers, and the checked-in preludes
(`.local/s122-prelude-ruling-qa-scratch/reach.py` and `inline_preludes.py`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
A prelude assembled another way could be missed.

| File | Cells | Helper sources to repair |
|---|---|---|
| `tests/repl_watch.rs` | `watch_emits_notification_when_loaded_module_source_changes`, `watch_does_not_notify_on_metadata_only_change`, `watch_cascade_invalidates_dependent_module_on_dep_change`, `watch_notification_uses_bracketed_file_format`, `watch_emits_per_module_notifications_without_truncation`, `watch_notification_appears_at_prompt_boundary_not_mid_result`, `watch_reload_recovers_two_generic_demands_without_replaying_stale_expression` (the export route only), `watch_recompiles_changed_module_eagerly`, `watch_errors_notification_appears_on_broken_source`, `watch_errors_block_evaluation_no_last_known_good`, `watch_clears_error_state_when_subsequent_edit_fixes_source`, `watch_type_error_reload_of_imported_module_blocks_without_hanging`, `watch_change_triggers_cache_directory_creation` | `mymod`, `mod_a`, `mod_b`, `generic_value`: the initial file and every `/sh echo` rewrite |
| `tests/search.rs` | the three `e3_search_session` cells | `lib/foo.cl` |
| `tests/macro_turn_marshal_leak_0889.rs` | both cells, through `mini_prelude` | `macdef.cl` and `macuse.cl`, in both children |

- **Weak oracles.** A cyclic setup fails at startup and can satisfy a cell
  that accepts or expects `[errors:]`, or a marginal pair whose children fail
  alike. Pin the setup:
  - in each `repl_watch` cell whose oracle a failed startup satisfies, a
    pre-edit evaluation succeeds. This includes the lost-wakeup safety fence;
  - in both 0889 cells, each child exits 0.
- **Clean.** `stdlib/` (13 reached modules, all opted out), `examples/lib/`,
  `repl/demos/lib/`, `tests/fixtures/` preludes and every other test prelude.
  `exemplar/` has no prelude of its own.
- **T5 is the negative by design**; it is not repaired.
- **Module fixtures (`dev`).** The two rows that asserted the retired
  exception are replaced by
  `src/cache/dependency_record/tests.rs::reload_edges_follow_the_prelude_fallback_bit`,
  `src/cache/dependency_record/tests.rs::a_null_import_is_no_reload_edge_and_a_named_prelude_import_is_one`,
  `src/session_v4/persistence_tests.rs::opted_out_prelude_dependency_loads_accepts_increments_and_reloads`
  and
  `src/session_v4/persistence_tests.rs::prelude_importing_a_module_with_the_fallback_bit_is_refused_as_a_cycle`.
- **Expected after the repair, before the correction.** Every repaired
  `repl_watch` cell that saves a helper fails with PD-2c's face. These are
  intentional REDs under ACT-1014. The metadata-only cell, `search` and 0889
  stay GREEN. After the correction, all of them pass.

### Allocation to `test`: one visit

- Author PD-1, PD-2 and PD-3, each with its control, in `spec_08_modules.rs`
  (PD-1) and `repl_persist.rs` (PD-2, PD-3), or where the file convention
  places them. `// spec: spec/08-modules.md §8.8.1` with §8.10.2.
- PD-1, PD-2 and PD-3 are new requirement cells and carry no `// defect:`.
  PD-2c is a regression repro:
  `class=enumeration-miss locus=src/cache/dependency_record.rs::reload_edges found=S122 owner=/dev`,
  provisional.
- Repair the fixtures above, with the precondition legs.
- Run the new cells and the four touched binaries on the delivered build.
  Report each RED's violated legs:
  - PD-1, PD-2, PD-3 and PD-2c fail on their condition legs only;
  - PD-1c and PD-3c pass;
  - each repaired RED fails only with PD-2c's face.

### Handoff to `design`(int), after `test`

One pass over the dependency predicate, private to `src/`:

1. The implicit import is an edge on the fresh-load path, in the reload graph
   and in the publication check. Retire the reach exception and its §1.2 text.
2. A null import of `prelude` is no dependency edge on any of those paths.
   Decide separately whether the cache-validity edges keep it.
3. T4: an edge source that survives the startup purge for an own-source
   failure, for both edge kinds; correct the §1.2.1 residual text.
4. T3: the cycle check for a macro clause published at its checkpoint
   ([int §6.11](../../design/int/int.md#611-module-cycles-at-publication)).

Module rows for `dev`, each proven by a planted fault:

- the fallback edge exists for a module the prelude reaches, directly and
  transitively, and the graph reports the cycle;
- a null import of `prelude` contributes no edge, so the opted-out helper is
  acyclic;
- the publication check sees the implicit edge whichever end publishes,
  including a helper save that drops its opt-out;
- the T3 and T4 rows allocated in the [reload basket](#handoffs-for-the-continuing-correction-no-carry).

### Design residuals — adjudication (2026-09-30)

The reload-tails design ([int §6.12](../../design/int/int.md#612-the-implicit-prelude-dependency),
[REPL lifecycle §1.2.1](../../design/int/repl-lifecycle.md#121-failure-dependencies))
names four residuals. QA judges three here. A residual that contradicts a
confirmed requirement is incomplete correction, not accepted debt.

| Residual | Judgment | Governing rule |
|---|---|---|
| Fresh load where the prelude reaches `x` only by `export` or qualified reference reports an unresolved name, not the cycle | **In scope; must be corrected now.** Not accepted | Spec §8.5.4 item 6: a qualified reference closing a cycle MUST be reported as a circular dependency naming the path, and MUST NOT surface as an unresolved name. §8.10.1 puts `export` in the graph, and the ruling in §8.8.1 admits no reach exception. PD-2's restart-parity leg already requires a session and a restart to report the same cycle |
| An own-source failure before the type pass (Pass 0 resolution, Pass 1 expansion) records no failure dependency | **In scope; must be corrected now.** Not accepted | REPL §14.2 step 4: dependents of a changed module MUST be recompiled whatever stage their failure reached. ACT-1011's own-source condition covers this. A missing imported name is the most common way a dependent fails against its dependency |
| Declared children are kept out of every cycle graph; spec §8.10.1 lists `mod` with no direction | **No ambiguity for this correction; no cell** | §8.3.8 makes a child's `super` import legal. An edge from parent to child would therefore make every `super` import a cycle, so that reading is excluded. The ruling did not change `mod`. Spec may clarify the wording; that change is not blocking |
| A declared child of a prelude dependency compiles against the in-flight prelude | **Unrelated intake:** ACT-1015 | The behaviour predates the ruling, and this correction does not change it. It is a suspected §8.8.2 and §8.10.3 order violation, and possibly a fresh-load/reload divergence. Phase 5 disposes of it (METHOD §2.4.1). It does not gate ACT-1014 |

The design's fourth residual, the entry's degraded re-drive, was not judged.

**Cost.** The design omitted the diagnostic for export or qualified reach on
cost. Cost does not waive an explicit MUST. It does bound the choice of
mechanism, which belongs to `design`. The walk over export targets with a
parse memo is one option. Any mechanism that reports the cycle at fresh load
is acceptable, and so is any single write site covering every own-source
failure stage. If `design` shows that no mechanism has bounded cost, the
question returns to the user as a proposal to relax §8.5.4 item 6 for prelude
reach. Until then, the residual is not a carry.

#### Added conditions

Common fixture for PD-4 and PD-5:

- `prelude.cl` exports `primitives` and defines a type `P`.
- `x.cl` uses `P` bare and has no prelude reference.
- `user.cl` uses `x`.
- The session starts acyclic, and the save adds the prelude's reach to `x`.

| ID | Condition | Plausible wrong outcome | Layer | Class |
|---|---|---|---|---|
| PD-4 | A save of `prelude.cl` adding `(export [x [...]])` is refused as a circular dependency naming `prelude` and `x`, with no `[updated: prelude.cl]`. A restart on the saved files reports the same cycle and does not report `P` as unresolved, unknown or undefined | The publication check does not follow `x`'s implicit edge, so the session accepts (ACT-1014's original face). Or the restart reports `P` unresolved (the design residual) | e2e REPL reload with a restart leg, `repl_persist.rs` | Acceptance, §8.8.1, §8.10.1, §8.10.2 |
| PD-5 | As PD-4, but the reach is a prelude function calling `x/...` qualified | As PD-4, through the recorded-edge source rather than the export declaration | Same | Acceptance, §8.5.4 item 6, §8.8.1 |
| PD-4c | `x.cl` carries `(import [prelude []])` and does not use `P`. The PD-4 save reports `[updated: prelude.cl]`, the re-exported name evaluates, and a restart agrees | The publication check treats the null import as an edge (face B at the publication seam) | Same | Acceptance control |
| T4-p0 | At startup `base.cl` lacks `c` and `lib.cl` holds `(import [base [c]])`, so `lib` fails in Pass 0. `user` imports `lib`. A save of `base.cl` adding `c` recompiles `lib` and then `user`, and a call through `lib` evaluates | Only `[updated: base.cl]` appears, and `lib` and `user` stay refused (the design's falsifier) | e2e REPL reload, beside the T4 twins | Acceptance, REPL §14.2 step 4, §14.6 |

- **Twin shape.** PD-4 and PD-5 make one assertion with the reach written two
  ways. A PD-5 control is not added, because the null-import predicate is one
  fact that PD-4c and PD-2c already exercise.
- **Why e2e.** The restart leg observes the user diagnostic at fresh load.
  The session leg composes the generation bit that reaches the publication
  check. No PD-1 to PD-3 cell reaches that check through the implicit edge,
  because the static gate refuses import-shaped reach first. PD-4 and PD-5
  are its only e2e witnesses.
- **Tags.** `// spec:` as the governing rule column. PD-4, PD-5 and PD-4c are
  requirement cells and carry no `// defect:`. T4-p0 carries the T4 twins'
  `// defect:` line.
- **Mode scope.** `--run` and `--link` share the restart's fresh load; PD-1
  already covers the parity of the three modes.
- **Before the correction.** `test` reports each cell's violated legs. QA
  predicts no leg.

**Module rows for `dev`** (added to the design's rows):

- a Pass-0 failure of `lib` through `(import [base [c]])` and through
  `(export [base [c]])` leaves `base` in `lib`'s scheduler record;
- a Pass-1 expansion failure of `lib` on a macro imported from `base` does the
  same;
- startup recovery carries each record past the purge;
- the chosen fresh-load mechanism reports `prelude -> x -> prelude` for
  export-only and qualified-only reach. It does not report the cycle when `x`
  null-imports the prelude.

**Existing evidence for the `mod` direction.** A wrongly added `mod` edge
would make `tests/spec_08_modules.rs::super_import_resolves_parent_fn` cyclic.
Limit: stdlib conformance probably adds a second witness through the stdlib's
test children, but QA has not verified that they load there.

### Completion

- PD-1 to PD-3 and their controls pass, and T5 passes.
- PD-4, PD-5, PD-4c and T4-p0 pass.
- T3 and both T4 twins pass; their controls stay GREEN.
- The repaired fixtures pass with their preconditions.
- The full suite has no RED outside open filings.

## Reload tails and the prelude dependency — final adequacy (2026-09-30)

**Authority.** Spec §8.5.4 edge 6, §8.8.1, §8.8.2, §8.10.1 and §8.10.2 as
ruled on 2026-09-30. The user has confirmed that the implicit import is an
ordinary dependency, that a helper opts out explicitly, and that reach creates
no exception. REPL §14.2 step 4 and §14.6 also govern. Design:
[int §6.11–§6.12](../../design/int/int.md#612-the-implicit-prelude-dependency)
and [REPL lifecycle §1.2.1](../../design/int/repl-lifecycle.md#121-failure-dependencies).

**Basis.**

- **Source.** `e4062202` plus the working tree.
  `git diff HEAD -- src crates stdlib Cargo.lock Cargo.toml` has sha256
  `889b6d26…399e7c`. The review inspected this hash, and the dev's full run
  and QA's acceptance ran on it. Only `src/` changed.
- **Test blobs:**
  - `repl_persist.rs` `42f89f90`, `repl_watch.rs` `8311a512`,
    `spec_08_modules.rs` `109ac41c`;
  - `search.rs` `06c3560a`, `macro_turn_marshal_leak_0889.rs` `515d4fb1`.
- **Binary.** The dev's full run built `bab7f4d2…85e9`. QA's `-p cranelisp`
  run relinked `9efdca8b…8f85` from the same source hash. No input file is
  newer than the full run. It is a debug build with default features, and no
  `CRANELISP_*` variable was set.

**Judgment.**

- **ACT-1011 and ACT-1013 are corrected and closed** (records below).
- **ACT-1014 stayed open here**, and later closed
  ([helper-end final adequacy](#act-1014-helper-end--final-adequacy-2026-09-30)).
  The helper-end row (review R1) found a real defect: in the session, a prelude `export` reach is reported as an
  unresolved name. It also exposed a leg that required the session to diverge
  from a restart. See the
  [attribution](#r1-helper-end-row--attribution-2026-09-30).
- No regression: the one full-suite RED was this plan's stale citation, now
  repaired.
- `review`(src) found no blocking finding
  (`.local/s122-reload-tails-review-result.md`). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- Public API is +0/−0 (`public_api_relocations`); `crates/` is untouched.

### Executed evidence

| Evidence | Result | Class |
|---|---|---|
| T3, T4 twins, T4-p0, T5, PD-1 to PD-5, PD-2c, PD-4c | RED on the pre-correction build `b3015064`, each on its allocated legs; GREEN now. The RED runs are in the `test` reports `s122-prelude-ruling-test-result.md` and `s122-reload-tails-extra-test-result.md` under `.local/` | Acceptance for the governing rules named in the authority above | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Controls: PD-1c, PD-3c, the T3 control, the ACT-1011 filed cell and its in-session control, T1, T2, the §8.5.4 reload pair, the `--run` cycle cells | GREEN before and after | Acceptance controls; the `--run` cells are safety fences |
| Repaired fixtures: 13 `repl_watch` cells, three `search` cells, two 0889 cells | GREEN, with preconditions pinned | Maintenance checks; the lost-wakeup cell is a safety fence |
| Dev full suite (`.local/s122-reload-tails-dev-scratch/full.log`) | 6,441 run, 6,440 passed, 1 skipped. The only failure was `citation_drift` on this plan. Nextest took 113.8 s, the build included 134 s, and stdlib conformance took 43.4 s. The §6.11/§6.12 cost falsifier is not triggered | Release evidence | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| QA acceptance (`.local/s122-reload-tails-final-qa-scratch/acceptance.log`) | `cranelisp` lib 987/987; `repl_persist` 90, `repl_watch` 15, `search` 42, 0889 2, `spec_08_modules` 129, all passing. `citation_drift` failed only on this section's then-missing anchor; it passes after this edit | Acceptance, fresh on the final source | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| Module rows (dev) | Eight single-fault plants (`plant-*.log`). Each turned its rows RED. `exit-record` turned all eight stages of the per-stage row RED (`plant-exit-record2.log`) | Module evidence |

### Reload-tails review dispositions

- **R1, part 1 — the helper end of the publication check: stands.** This row
  goes directly to `dev`, as the readiness allocated.
  - When the prelude reaches `x` through `export` or a qualified reference, a
    save of `x.cl` that drops `(import [prelude []])` is caught only by the
    publication check. The static gate follows imports only, and precedence
    needs a failure. The plan rebuilds `x` first, so the check refuses the
    prelude, which is the last-rebuilt member, and not `x`.
  - `x`'s staged bit must be recomputed from the saved source.
  - No row or cell performs that transition. The existing rows fix the
    helper's bit or put the prelude at the publishing end. The only plant
    of the bit turned the prelude-end row RED alone.
  - PD-4 and PD-5 observe the helper end with an unchanged bit only. The
    review traced this path; it has not been plant-proven.
  - **Plausible wrong outcome:** the session accepts a live cycle that a
    restart refuses.
  - **Row and plants:** the condition was repaired after the row ran. See the
    [attribution](#r1-helper-end-row--attribution-2026-09-30).
- **R1, part 2 — transitive reach: withdrawn.**
  - The discriminating property is that the edge is read at a walked,
    non-root module. That is exercised in each graph:
    - the static gate from root `c` (`c -> prelude -> x -> prelude`);
    - the publication row, where `x` is a walked live table;
    - the precedence row (`x -> prelude -> a -> x`).
  - Multi-hop walking predates the correction and is evidenced by §6.9 and
    §6.11.
- **A1 — alias-qualified reach in the precedence walk: not reproduced.**
  - The review's shape was run on `9efdca8b` in `--run` and at REPL startup,
    with an alias twin and a plain-name twin. All 48 runs reported
    `x -> prelude -> a -> x` (`a1probe.py`).
  - The design's determinism claim therefore stays *asserted with a named
    falsifier*. Falsifier: under that shape, a fresh load reports
    `unknown type P`.
  - `design`(int) chooses between file-derived aliases and a narrower claim.
    This is a diagnostic observer and does not gate.
- **A2** (the §6.12 outcome narrative and falsifier scope): `design`(int)
  wording. The end state matches PD-4.
- **A3** (who sets the bit, and one prelude constant): `dev`, at its next
  touch.

### R1 helper-end row — attribution (2026-09-30)

**Basis.**

- Source `d056842f…` on `e4062202`, built to `target/debug/cranelisp` <!-- doc-check: literal reason="Build output path named on purpose" -->
  `b8ea2866…`.
- The probes drove the REPL watcher as `repl_persist.rs` `save` does, then
  restarted with `--no-cache`. Probes and logs are in
  `.local/s122-helper-followon-qa-scratch/`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- The `dev` trace of the three passes is in
  `.local/s122-reload-tails-followup-dev-result.md`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->

**Observations.** Each probe ran once. The `--run` probe ran three times.

| Probe | Session | Restart |
|---|---|---|
| R: `x.cl` drops the opt-out; prelude `export`s `x` | `[updated: x.cl]`; prelude reports `'one' not found in module 'x'` | prelude refused, naming `prelude -> x -> prelude`; `/sig x/one` answers |
| R, prelude calls `x/one` | `[updated: x.cl]`; prelude refused, naming `x -> prelude -> x` | as above |
| C1: PD-4's direction; `x` has the bit on and uses no prelude name (`export` / qualified) | `[updated: x.cl]`; prelude reports the unresolved name / the cycle | prelude refused, naming the cycle; `x` compiled |
| C2: C1, except that `x` calls the prelude's `two` | `x` refused, naming `x -> prelude -> x`; the prelude's `export` notice is still the unresolved name | `x` refused, naming the cycle |
| PD-4's own fixture | `x` refused, naming the cycle; the prelude's notice is `'one' not found in module 'x'` | the cycle |
| G: a save of `a` closes `a -> b -> a`; `b` uses only `a`'s Pass-0 re-export `a/k` | `a` refused, naming the cycle; `[updated: b.cl]`, `[updated: user.cl]` | `b` and `user` fail with `dependency 'a' failed`; `/sig b/g` unknown |
| G2: G, except that `b` also calls `a/f` | `a`, `b` and `user` refused | as the session |
| G-export: G, except that the save closes the cycle by `(export [b [g]])` | `'g' not found in module 'b'`; `[updated: b.cl]` | the same unresolved name; `--run` too, in 3 of 3 runs |

**Attribution.**

- **The row's `x`-refused leg was a QA condition error.** The restart
  compiles `x` and refuses the prelude, and the session ends the same way.
  REPL §14.6 makes the restart the reference.
  - The leg traced to review R1's reading, "caught at `x`'s own generation".
  - It also traced to REPL lifecycle §1.2's follow-on claim.
  - If that claim were realised for the implicit edge, the session would
    diverge from the restart.
  - The condition is repaired in ACT-1014 Open item 1.
- **Defect, in ACT-1014's scope.** In the session, the prelude's re-attempt
  against the failed `x` table reports an `export` reach as an unresolved
  name. Seen in R, C1 and PD-4. In R and C1 it is the only notice, so the
  cycle is never named. The restart names the cycle.
  - Class: provisional; set at correction.
  - Entered at `design`: cycle precedence covers only modules with the bit on.
  - Coverage limit: PD-4's session leg accepts any cycle notice, and `x`'s
    notice satisfies it.
- **Defect outside the prelude (ACT-1016 Face 1).** The follow-on does not
  fail an earlier member because its dependency failed.
  - A member fails only when it uses a name that the failed table lacks.
    G and G2 differ in that alone. C1 and C2 differ in the same way.
  - For explicit edges the session then diverges from the restart.
  - Entered at `design`: the REPL lifecycle §1.2 Cycles sentence has no
    realising mechanism.
  - Coverage: every cycle-reload fixture had a dependent that used a missing
    name.
  - Refuter: a member that uses nothing missing from the failed table ends
    failed.
- **Defect outside the prelude (ACT-1016 Face 2).** A cycle closed by
  `export` is reported as an unresolved name in every mode. This falsifies
  int §6.12's premise that every non-prelude edge waits at a fresh load.
- **Limit.** The mechanism is supported by the controls and by `dev`'s pass
  trace. QA did not observe the failed tables' edge sets directly, because
  the source was read-only.

**Allocation.**

- **`dev`, with the correction.** Re-realise the session row to ACT-1014's
  repaired condition, including the twin leg in PD-4's direction. Observe it
  RED on the `export` variant for the unresolved-name reason, then GREEN, and
  prove it against the kept-bit plant.
- **No `test` visit for ACT-1014.** PD-4's shape shares the follow-on seam
  with the row's twin leg.
- **ACT-1016:** as filed. Its rows join the correction's change-set if
  `design`'s correction changes the follow-on for explicit edges.

### Face C

- **Face:** a prelude that publishes a definition refuses its opted-out
  import at fresh load.
- **Witnesses:** the repaired
  `repl_watch::watch_errors_block_evaluation_no_last_known_good` (REPL
  startup) and PD-4c's restart leg. Both went RED on `b3015064` and are GREEN
  now.
- **Unit row:** `publication_cycle_reads_no_edge_through_a_null_import`,
  proven by the null-edge plant.
- **No cell is added for every mode.** `--run` and `--link` share the
  restart's fresh load, and PD-1 carries mode parity.
- **Falsifier:** `--run` refuses PD-1c's prelude once it gains a `defn`.

### Residuals

- **ACT-1015** stays unmeasured intake. It is not a carry and does not gate
  this correction.
- **As-built over-approximations, accepted:**
  - the prelude edge is recorded with no prelude file;
  - precedence replaces a different cycle report.

  Each changes a diagnostic or costs a recompile. Neither changes an outcome.
- **Earlier residuals stand:**
  - `/mod` dotted and lib-directory targets;
  - a `(mod y)` at a later turn (ACT-0995);
  - the purge refusal (review A1 of the basket);
  - the exit-1 observation at `/quit`.

### Mechanical items at commit (`test`, comment only)

- Strip "DEFECT (open)" and add `fixed=S122/<sha>` on these cells:
  - T3, both T4 twins, T4-p0, T5 and PD-2c;
  - the basket's
    `watch_fix_of_dependency_failed_at_startup_recompiles_its_dependents`,
    `watch_save_closing_qualified_module_cycle_reports_circular_dependency`
    and `spec_08_modules::fq_ref_cycle_repl_startup_reports_circular_dependency_like_run`,
    with the prose the basket record gives.
- Rewrite T5's "pending the ruling" comment.
- Apply the earlier `cargo fmt` hunks.

### Traceability

- **Restored in `spec/08-modules.md`:**
  - §8.8 by `def1_prelude_provided_defn_called_bare_enters_codegen_batch`;
  - §8.10 by `module_cycle_detection_neg`.
  - `prelude_like_reexport_compiles` is not restored to §8.8: it loads no
    prelude, and its `// spec:` is §8.4.
- **Annotated:**
  - §8.8.1's dependency paragraph;
  - §8.8.2's order sentence;
  - §8.10.1's implicit-import edge;
  - §8.5.4 edge 6: the macro-clause face, and prelude qualified reach;
  - REPL §14.2 step 4 and §14.6: the own-source and Pass-0 startup faces.

### ACT-1011 — startup-failed dependents recompile (closed)

- **Faces.**
  - The filed cascade face.
  - `c-new`, a module newly imported by a failing save.
  - The own-source startup face, through an `import` or a qualified
    reference.
  - The Pass-0 face (T4-p0).
- **Resolution.** [REPL lifecycle §1.2.1](../../design/int/repl-lifecycle.md#121-failure-dependencies):
  - a set-valued failure record;
  - one attempt-failure exit that records the attempt's dependencies at every
    stage;
  - startup recovery carries the record past the purge.
- **Evidence.**
  - Each face's cell went RED, then GREEN.
  - The per-stage row and the plan row are plant-proven.
- QA deleted ACT-1011; this subsection is its record.

### ACT-1013 — every publication closing a qualified cycle is refused (closed)

- **Faces.**
  - Reload.
  - Fresh load.
  - Increment (T1).
  - A macro clause published at its checkpoint (T3).
- **Resolution.** The single cycle check in commit planning, which the
  prepared cluster and the macro checkpoint both reach
  ([int §6.11](../../design/int/int.md#611-module-cycles-at-publication)).
- **Evidence.**
  - T3 went RED, then GREEN, and its control stayed GREEN.
  - The checkpoint rows are plant-proven: `checkpoint-check` and
    `checkpoint-later`.
  - The `--run` cycle cells stayed GREEN.
- QA deleted ACT-1013; this subsection is its record.

## ACT-1014 helper end — final adequacy (2026-09-30)

**Authority.** As in the
[reload-tails final adequacy](#reload-tails-and-the-prelude-dependency--final-adequacy-2026-09-30),
with ACT-1014 Open item 1 as QA repaired it in the
[attribution](#r1-helper-end-row--attribution-2026-09-30). Design:
[int §6.11](../../design/int/int.md#611-module-cycles-at-publication)'s
Pass-0 fail-fast and §6.12's helper-end outcome.

**Basis.**

- **Source.** `e4062202` plus the working tree.
  `git diff HEAD -- src crates stdlib Cargo.lock Cargo.toml` has sha256
  `f0d1006f…aa1bd4e6`, checked by QA, `dev` and `review`. Only `src/`
  changed after `d056842f…`.
- **Test blobs** are unchanged from the reload-tails basis.
- **Currency.** No file under `src/`, `crates/`, `tests/` or `stdlib/` is
  newer than `dev`'s bounded run.
- **Runs.** QA ran nothing. The judgment rests on `dev`'s logs in
  `.local/s122-helper-followon-dev-scratch/`, which QA read. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Review.** `.local/s122-helper-followon-review-result.md`, the single <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  finding-scoped re-review.

**Judgment.**

- **ACT-1014 is corrected and closed**, together with P16 of the
  reconciliation. Every Completion criterion is met, and the review found
  no blocking or required finding.
- The correction is private to `src/`. Public API, carriers, schema and ABI
  are unchanged.

### Executed evidence

| Evidence | Result | Class |
|---|---|---|
| Session row `helper_save_dropping_its_prelude_opt_out_is_refused_as_a_cycle`: two reaches (`export` and `x/one`), each at the helper end and in the twin direction | The `export` legs were RED before the fix with the prelude notice `'one' not found in module 'x'`, as the attribution predicted. The qualified legs were GREEN. After the fix, all four legs are GREEN: each names the cycle, reports no unresolved name, ends as the in-process restart does, and accepts the restoring save | Acceptance for ACT-1014 Open item 1 |
| Plant: kept bit | The row turns RED. All four closing saves are accepted with no cycle named (`plant-keep-bit.log`) | Instrument detection |
| Plant: fail-fast absent | The row turns RED with exactly the pre-fix `export` notices (`plant-fail-fast-absent.log`) | Instrument detection. This log also records the pre-fix RED reason, which the `dev` report states but did not log separately |
| Module rows `bare_module_name_tests::pass0_declaration_of_a_failed_module_fails_with_its_error` and `…_of_a_compiled_module_installs_its_names` | The positive row was RED on all four legs before the fix and is GREEN after. The negative row, which differs only in the dependency's standing, is GREEN before and after. The fail-fast plant turns the positive row RED and leaves the negative row GREEN | Module evidence for §6.11's Pass-0 fail-fast |
| Seam row `worker::tests::publication_cycle_follows_the_staged_module_s_own_prelude_edge`, holding the staged-edge plant | GREEN; plant-proven at `d056842f…` | Module evidence |
| `dev` bounded run: workspace lib, `spec_08_modules`, `repl_persist`, `repl_watch` | 4,047 of 4,047 passed (`bounded.log`) | Acceptance, current on the final source |
| `dev` adjacent run: `search`, 0889, `repl_lifecycle`, `cache`, `repl_introspection` | 365 of 365 passed (`adjacent.log`) | Regression evidence |
| `citation_drift` | 3 of 3 passed | Maintenance check |

- **The restart the row compares against is in-process.** It is a
  `no_cache` session on the saved files. Its standing matched QA's binary
  restart probes: `x` compiled and the prelude refused.
- **No full-suite rerun.** The last full run, at `889b6d26…`, had one
  failure: a stale plan citation, since repaired. QA found no reason to
  rerun:
  - The only changed diagnostic is the refusal text for an `import` or
    `export` of a failed module. Outside the bounded tiers, only
    `index_race_foreground_0604` and `repl_persist_race` mention
    `not found in module`. Both assert its absence in runs where no module
    fails.
  - **Cost.** The §6.11 and §6.12 cost claims measure the per-cluster walk,
    which this correction does not touch. It adds one scheduler lock for
    each `import` or `export` of a module that has a table. The A1 walk
    reads files only when an attempt has failed. The claim keeps its
    falsifier: a material rise in full-suite wall time. The next checkpoint's
    full run supplies that measurement.

### Review dispositions

- **N1: the fail-fast's location and stutter.** Classified as intake
  ACT-1017 (resolved S123; filing in Git history).
  It does not gate ACT-1014: every ACT-1014 condition holds, and the outcome
  is correct. The reused builder places the failed dependency's span, with
  no file, under the dependent's file header. It also repeats the
  `module error at …:` prefix. Both behaviours already existed on the
  qualified-reference and `block_for_typecheck` paths. This correction
  extends them to every Pass-0 `import` or `export` of a failed module.
  `design`(int) corrects §6.11's "only the message changes" wording.
- **N2** (the `refuse_failed_table` doc comment): `dev`, at its next touch.
  It carries no evidence authority.
- **N3** (stale status lines in int §6.11, §6.12 and `s122-closure.md`):
  `design`(int), mechanically.

### The new `export` refusal

- **Face.** An `export` of a name that a failed table still holds is now
  refused, as §8.10.3 allows.
- **Evidence.** The positive module row covers it, and the fail-fast sits
  before the eval/pool branch, so it applies in every mode by construction.
- **No e2e cell.** The dependent is rejected whichever way this path
  resolves; only the message differs. At a fresh load, that message is
  ACT-1016 Face 2's, which awaits its disposition.

### Residuals

- **ACT-1016** stays unscheduled intake awaiting `sprint` and the user.
  ACT-1014's correction was not directed at either face, and neither was
  re-probed on `f0d1006f…`.
- **ACT-1015** stays unmeasured intake.
- **ACT-1017** is new intake for Phase 5 disposition.
- **Earlier residuals stand**, as the reload-tails final adequacy lists
  them.

### Traceability

- **Annotated in `spec/08-modules.md` §8.8.1:** the helper-end row replaces
  the `[S122 … ACT-1014]` gap tag, as `Tested+Neg`. Its negatives are that
  no unresolved name is reported and that the restoring save is accepted.

### ACT-1014 — the implicit prelude import as a dependency (closed)

- **Faces.**
  - A: a module the prelude reaches without a prelude reference was
    accepted in every mode.
  - B: the null-import opt-out broke reload (PD-2c).
  - C: a prelude that publishes a definition refused its opted-out import
    at a fresh load.
  - T5: a session diverged from a restart.
  - The helper end: a save that closes the cycle through the helper's
    implicit edge reported an `export` reach as an unresolved name.
- **Resolution.**
  [Int §6.12](../../design/int/int.md#612-the-implicit-prelude-dependency):
  - the bit is a dependency edge in the static gate, the reload graph and
    the publication check;
  - a null import is no edge;
  - §6.11's Pass-0 fail-fast refuses an `import` or `export` of a failed
    module.
- **Evidence.**
  - T5, PD-1 to PD-5, PD-2c and PD-4c went RED, then GREEN
    ([reload-tails final adequacy](#reload-tails-and-the-prelude-dependency--final-adequacy-2026-09-30)).
  - The helper-end row went RED, then GREEN, and both allocated plants turn
    it RED (above).
- QA deleted ACT-1014; this subsection is its record.

## ACT-1037 `vec-set` index guard — adequacy and Phase-6b intake (2026-10-01)

**Authority.** `spec/12-runtime.md` §12.7.2.1 and §12.7.8 items 4 and 5;
[s122-closure §9](../../design/backend/s122-closure.md#9-act-1037--vec-set-index-guard)
and [backend §7](../../design/backend/backend.md#7-runtime-failure), "One Vec
index guard".

**Basis.**

- **Source.** `88bbbd12` plus the Phase-6 working tree; the ACT-1037 change is
  private to `crates/cranelisp-backend/src/compiler/`.
- **Review.** `.local/s122-6a/review3-result.md`: no blocking finding. Both <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  of `dev`'s deviations are accepted. Finding 1, the design record, is
  `design`'s; advisory 3 is consumed below.
- **Pre-fix record.** `.local/s122-6b-test-focused.log` (2026-09-30 22:05). <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **Runs.** QA's focused runs on 2026-10-01 against the current build, with
  `/tmp` at 24 MB free: nextest `0e596ae5…` and `345164c1…`. `test`'s W3
  focused run `1283700a…` (367 of 379; the 12 failures are the intended
  REDs) is reported, not stored: nextest keeps no run record here.

**Judgment.** ACT-1037 is adequately evidenced and **closed**. Every
completion criterion is met: each cell went RED for the intended reason and is
GREEN after the correction, in every mode, and C1 and C2 still pass. The
`--link` leg's GREEN rests on `test`'s W3 run (limits below).

### Executed evidence

| Evidence | Pre-fix | Post-fix | Class |
|---|---|---|---|
| Five REPL cells: unique `9`, `-1`, `3`; shared `9`; heap elements `5` | all FAIL (22:05 log) | all PASS (`0e596ae5`) | Acceptance, §12.7.2.1 |
| `vec_set_dynamic_out_of_range_index_panics_in_every_mode` | FAIL in all three modes, each observing `3` (the unchecked write) | REPL and `--run` observe `77` (`345164c1`); `--link` observed by `test`'s W3 run | Acceptance, §12.7.2.1 in every mode |
| C1 `vec_get_index_past_length_panics_and_session_continues`; C2 `vec_set_in_range_index_writes_without_panic_neg`; the in-range every-mode control | PASS | PASS (the `--link` leg of the control as above) | Detection and silent legs of the predicate |
| Backend module cells: `index_guard_tests` (8), the wrapper cells, `vec_set_copy_path_panics_out_of_range`, the COW polarity and `vec_set_rc` rows | the new cells were not run pre-fix | 101 of 101 PASS (`0e596ae5`) | Module evidence |
| `clif_golden_lane_no_drift` after `test`'s re-baseline | — | PASS | Maintenance check; `test` reports the diff as guard-only |

- The one failure in `0e596ae5` is the ACT-1040 `vec-set` sibling,
  `callee_vec_set_bounds_panic_with_vec_consumer_is_reported`. It is RED for
  its intended reason (SIGSEGV), as §9.2 predicts.
- QA's `--link` legs failed with `No space left on device` from the linker in
  `/tmp`. That is environmental. It is not a product observation in either
  direction.

### Limits

- **Pre-fix module RED is not observed (review advisory 3).**
  `index_guard_tests.rs` uses the new three-case type, so it cannot compile
  on the pre-fix tree. No pre-fix run of the runnable module cells (the copy
  path and value-position cells) is recorded. QA does not claim their RED.
  - **Why this is sufficient.** The independent e2e cells observed RED then
    GREEN for each case the guard serves: proven-unique (the literal cells),
    known-shared (R4) and a compiled function with a dynamic index. Coverage
    of every lowering is structural: one core opens with the guard, and
    `vec-set-copy` has one emission site (verified by `review` at source).
  - **Not re-established.** Running the module cells against the pre-fix
    source needs a source revert, which is not `qa`'s. A second detection
    proof would add no discrimination beyond the e2e cells.
- **The `--link` GREEN is `test`'s observation.** W4's full suite
  re-observes it. A RED there is a regression and new intake, not a
  reopening of this record.
- **The dynamic-rc-probe case has no e2e cell.** Its guard is the shared
  opening of the core; its module cell is
  `dynamic_vec_set_on_a_shared_source_panics_out_of_range`.
- **The heap-element leak on a panic**, where `compile_vec_set` raises the
  new element's count before the guard (review advisory 2), is permitted by
  §12.7.8 item 4. It is not a condition.

### Coverage-gap attribution

The §12.7.2.1 row had been `[S18]` since S18, and no cell called `vec-set`
out of range. The gap was per-operation: the row names two operations, and
evidence existed for neither, so no single missing cell looked like a hole.
The systematic control is the rule in §Traceability that each operation in a
row gets its own evidence. The same reading of §12.7.2.1 found the stack
overflow row still untested. The division row was evidenced by
`uncaught_runtime_panic_surfaces_message_and_clean_exit_run` and is now
annotated. Stack overflow stays `[S18]`; it is implementation-defined and no
risk is allocated to it now.

### Intake

- **(a) Scalar-result callee panics: filed as
  ACT-1042 (closed).**
  - `design`(backend)'s Q1 (a loop driven by a panicking helper's `Int`
    result hangs the REPL) and Q2 (a later panic replaces the first message).
  - The mechanism is ACT-1040's, reached through a result whose `0` is a
    value. The overwrite was confirmed at the language-panic entry in
    `panic.rs` (removed by S126 row PN-1), which,
    unlike the ferry's `set_runtime_error`, does not keep the first error.
  - Not memory-unsafe. Option A0 does not close it; option A does.
  - The REDs are allocated now; the fix follows the user's ACT-1040 decision.
  - QA did not re-probe (running the binary was unavailable). The filing
    names the in-frame discriminator for `test`.
- **(b) `lenient_vec_map_reduce_parallelizes` missed its threshold in 2 of 3
  runs under external CPU load: no defect.**
  - The cell already follows the speedup-witness rule in §Traceability:
    best of four attempts, a 0.7 margin against about 3× measured in
    isolation, and value equality on every attempt.
  - Its premise is idle cores. External load that saturates them for the
    whole cell removes the speedup it measures, and no number of attempts
    restores it. The observation is outside the premise.
  - No Phase-6 change reaches the path. The workload uses only `vec-get` and
    `vec-len`, whose emission the ACT-1037 cells pin byte-identical, and the
    `apply.rs` and `entry_convention.rs` edits are comments. It passed in the
    checkpoint suite.
  - **Falsifier.** A failure with no external load, such as in W4's full
    suite, is a regression and intake.
  - **Advisory allocation to `test`:** a contention-immune premise leg
    (`CRANELISP_SPARK_STATS` spawns > 0 on the lenient leg, as in ACT-1038).
    A future miss then separates "sparked but not faster", which is host
    contention, from "not sparked", which is a product regression. The
    threshold is unchanged. `sprint` schedules it or carries it.
- **(c) Examples need a committed `--link` cell: warranted.**
  - `examples/AGENTS.md` makes `--link`-then-execute part of the
    learning-sequence gate, but only a manual sweep at sprint open and close
    runs it. W3's `--link` pass was a one-off.
  - **Residual.** A `--link`-only regression in a composition that no
    `run_through_all_modes` cell links: the platform-linking IO examples,
    directory projects with `Cranelisp.toml` and `lib/`, or 38. It is found at
    the next sweep, after a sprint of changes, rather than by the change
    that caused it.
  - **Cost.** One link and one execution per entry. The expected exits
    already exist in `expected_exits()`.
  - **Allocation to `test`:** a separate `#[test]` beside
    `every_example_runs_with_documented_exit`, over the same table plus the
    16 and 37 directory projects. It runs from `examples/` with
    `CRANELISP_PLATFORM_PATH` set and null stdin, writes the artifact into a
    per-test temporary directory with `-o`, and uses the same `Outcome`
    distinction between signal and exit. Keep its added wall time near 20 s;
    parallelize rows if it exceeds that. No cold-cache leg (`cache.rs` owns
    cache behaviour).
  - **Class.** A maintenance check on the learning sequence, not acceptance
    authority for language rows. A failure is a suspected defect routed to
    `qa` (`examples/AGENTS.md` rule 2).
- **(d) Six stale "RED on HEAD" framings in `tests/repl_persist.rs`: routed
  to `test`, comment only.**
  - The cells are `persist_macro_defining_macro_use_survives_restart`, whose
    inline "exits 1 at load today" comment is also stale, and
    `persist_failed_import_not_written_to_backing_neg`,
    `persist_bad_import_then_run_succeeds_e2e`,
    `persist_failed_export_not_written_to_backing_neg`,
    `persist_bare_expr_not_written_to_backing_neg` and
    `persist_bare_expr_then_run_module_clean_e2e`.
  - All six pass in the checkpoint suite, and FIXMEs 0548 and 0549 are
    closed.
  - Restate each in the past tense, per the defect-repro rule in
    `tests/AGENTS.md`, at the next touch or the close commit. No filing.

### Traceability

- **`spec/12-runtime.md`:**
  - the §12.7.2.1 Vec row is `Tested+Neg`, and the division row `Tested`;
  - the §12.7.2.1 heading carries the untested stack-overflow row;
  - §12.7.2, §12.7.4, §12.7.4.1 and §12.7.8 items 2, 4 and 5 cite
    ACT-1040 and ACT-1042, with the corrected `vec-set` faces tested;
  - §12.7.5 cites the ACT-1041 RED, observed RED for the intended reason on
    2026-10-01.
- **`spec/05-definitions.md` §5.13.1** is partial, citing the ACT-0985 RED
  `impl_body_uses_impl_declared_later_in_cluster`. QA did not run it, because
  its legs link.
- **Navigation.** PLAN's coverage table gains the learning-sequence row for
  the two new example cells.

### ACT-1037 — `vec-set` bounds check (closed)

- **Faces.** On a uniquely held Vec, an index of −1, the length or beyond
  corrupted the heap. On a shared Vec, the write was silently dropped.
- **Resolution.** One guard, shared with `vec-get`, opens the single
  `vec-set` core in all three uniqueness cases
  ([s122-closure §9](../../design/backend/s122-closure.md#9-act-1037--vec-set-index-guard)).
- **Evidence.** Above. The `// defect:` loci stay where the bug lived:
  `emit_vec_set_cow_core`, and `vec_set_copy` for R4.
- QA deleted ACT-1037; this subsection is its record.

## Phase-6b intake: `docs` transcript leads (2026-10-01)

QA ran the debug binary built after `88bbbd12` with the Phase-6 working tree,
in fresh directories under `.local/qa-s122-6b/`, with no stdlib. It ran no <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
Cargo command.

- **(1) Parse-failed reload: confirmed defect, filed as
  [ACT-1044](#act-1044--parse-failed-reload-kept-the-previous-namespace-closed).**
  - A module saved with a parse error keeps its previous namespace. Its
    dependents recompile against that namespace, stay unlocked and have their
    files regenerated.
  - The discriminator is the type-error sibling, observed at the
    introspection seam.
  - The RED is allocated to `test` and the unit leg to `dev`.
  - Coverage gap: §14.5's failure causes were varied only on the lock
    observable.
- **(2) `/quit` exit status: a spec gap, not a defect.**
  - No REPL requirement states the process exit status at `/quit` or EOF, or
    whether session end re-reports outstanding failures. It is routed to
    `spec` through `sprint`, for the user to rule.
  - The observed status is incidental. `run_repl` propagates
    `wait_object_complete()`, and a failure reaching object completion
    exits 1.
    - A locked entry that fails at type check exits 1.
    - A locked entry that fails to parse exits 0.
    - A locked dependency whose failure does not reach the entry exits 0.
  - The reprinted line's location and prefix widen
    ACT-1017 (resolved S123; filing in Git history).
- **(3) FIXME 0907 obligation 2, docs leg:** already recorded as satisfied
  on 2026-09-30. QA re-checked `user/` for refusal-era text and found none.
- **Traceability.** The REPL §14.5 heading and item 2 cite ACT-1044.

## Session lock, `/quit` status and `--test` environment — evidence delta (2026-10-01)

**Basis.** Tree `88bbbd12` plus the Phase-6 working tree. QA ran no Cargo.
Probes ran a copy of `target/debug/cranelisp` (sha256 `f4e0939b…6dd16`, <!-- doc-check: literal reason="Build output path named on purpose" -->
built 2026-10-01 00:09, after `88bbbd12`) in fresh directories under
`.local/qa-s122-6b-lock/`, with no stdlib; `probe.py` there reproduces <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
every observation below. The binary predates the uncommitted edits to
`src/process_form.rs`, `src/save.rs` and `src/syntax.rs`. The lock seams
(`src/repl/mod.rs::process_commands`, `src/session_v4/lifecycle.rs`,
`src/main.rs::run_repl`) match `88bbbd12`.

**Authority.**

- User rulings in [SPRINT](../../sprints/archive/sprint-122.md): "REPL rulings:
  failed-save lock, /quit status, --test environment" and "Session-lock
  questions answered".
- REPL [§14.2 step 4, §14.4–§14.6 and the §14.5 session lock](../../repl/spec/14-file-watching.md),
  §14.8 (same file),
  [§15.1 and §15.2.3](../../repl/spec/15-session-persistence.md),
  [§18.8](../../repl/spec/18-redefinition.md),
  [§0.1 and §0.7](../../repl/spec/00-cli-invocation.md) and
  [§3.9](../../repl/spec/03-slash-commands.md).

**Judgment: ready.** The three boundary questions LQ-1 to LQ-3 are answered
by §14.5 (below). The review rulings of 2026-10-01 extend the cells
([review findings 1–3](#review-findings-13--e2e-allocation-2026-10-01)), and
so does the finding-scoped re-check
([R1–R3](#review-re-check-r1r3--e2e-allocation-2026-10-02)).

**Superseded citations.** Records in this plan dated before 2026-10-01 cite
"§14.5 item 5", the per-module lock. That item no longer exists. Its
content is now the §14.5 session-lock paragraph. Those records keep their
historical wording; the conditions below govern.

### Readings adopted

- **The lock is one session state.** It stands while the error set is
  non-empty, whatever put a module there. Cells observe refusal outside the
  failed module as well as inside it.
- **The refusal's content is normative; its wording is not.** A cell observes
  that the refusal contains each failing file's name (`lib.cl`, not the module
  name `lib`) and the save remedy, matched as the case-insensitive word
  `save`. The §14.8 cells match `restart` in the same way. A cell reads a
  refusal from a turn that no save notification shares.
- **"Not reported" means no notification.** While a dependency stands failed,
  no `[errors: <dependent>]` and no `[updated: <dependent>]` appears for its
  dependents before the fixing save.
- **The rebuild on release is observed by behaviour.** A call through the
  dependent yields the fixed dependency's value. The existing chain cells
  already pin the `[updated:]` notices for the rebuilt dependents; they stay.

### Observed before the fix

| Probe | Observed | Requirement violated |
|---|---|---|
| Entry type failure at startup, then `(defn broken [] 2)` and `(defn other [] 3)` | both accepted; `user.cl` regenerated | §15.2.3: no repair at the prompt |
| Dependency `lib.cl` type failure at startup, then `(defn h [] 2)` in `user` | accepted; `user.cl` regenerated and reordered | §14.5: startup trigger |
| `lib.cl` loaded by `/mod`, unrelated to `user`, saved with a type error; then `(defn h [] 2)` in `user` | accepted; `user.cl` regenerated; `(g)` refused | §14.5: every code turn refused |
| `/mod bad` where `bad.cl` fails | load error printed; then `(defn h [] 2)` accepted and `(g)` evaluates | §14.5 and §3.9: `/mod` trigger |
| `math.cl` saved with a type error | `[errors: math.cl]` and `[errors: user.cl]` | §14.5: dependents not reported |
| `math.cl` saved with a parse error | `[updated: user.cl]`; `(defn g [] 1)` accepted; `user.cl` regenerated; `/sig math/sq` shows the signature | §14.2 step 2, §14.5 items 1–2, the lock (ACT-1044) |
| Expression and definition refusals | `module 'math', 'user' has errors`; `Cannot define in module 'user'` | §14.5: names the failing files |
| `/quit` while locked (entry type failure; dependency type failure; two failing dependencies) | exit 1; the failure reprinted on stderr | §0.1 |
| EOF while locked (dependency type failure) | exit 1; the failure reprinted on stderr | §0.1 |
| `/quit` while locked by a parse failure, or after release | exit 0 | — |
| The fixing save after a dependency failure | `[updated: math.cl]`, `[updated: user.cl]`, and `(f)` gives the new value | — (conforms) |

### Conditions (new or extended cells, `test`)

All are acceptance evidence. All are e2e cells in `tests/repl_persist.rs`
(lock) and `tests/repl_lifecycle.rs` (`/quit`), unless `test` chooses another
REPL file. Each new or extended leg must be observed RED, for the reason
recorded, before `dev` starts.

| ID | Condition | Plausible wrong outcome | Before the fix |
|---|---|---|---|
| SL-1 | Session-wide refusal. `user.cl` holds `(defn g [] 1)`; `lib.cl` is loaded by `/mod lib` then `/mod user`, and `user` does not depend on it. Save `lib.cl` with a type error. Then: `(defn h [] 2)` and `(deftype U [:primitives/Int n])` are refused; `/sig h` and `/info U` show both undefined; `(g)` is refused; each refusal names `lib.cl` and the save remedy; `/help` answers; and a `/sh cp` snapshot shows `user.cl` byte-identical. A save of `user.cl` as `(defn g [] 7)` gives `[updated: user.cl]`, and `(g)` is still refused. A fixing save of `lib.cl` releases: `(g)` gives 7, `(defn h [] 2)` is accepted, and `user.cl` holds `g` 7 and `h` once each (§14.5, §14.2, §15.1) | The lock is scoped to the failed module (observed). A structural turn bypasses a definition-only gate. The lock suppresses the watcher, so the `user.cl` save is not recompiled. The refusal names the module, not the file (observed) | RED at the definition, file and naming legs |
| SL-2 | Parse failure of a dependency (ACT-1044). `math.cl` is `(defn sq [x] (primitives/mul-i64 x x))`; `user.cl` imports `sq` and defines `(defn f [] (sq 3))`; `(f)` gives 9. Save `math.cl` with a parse error. Before the fixing save, no `[updated: user.cl]` or `[errors: user.cl]` appears; `(defn g [] 1)` is refused and `user.cl` is byte-identical; `/sig math/sq` reports an unknown symbol; `(f)` is refused. Fixing save `(defn sq [x] (primitives/add-i64 x x))`: `(f)` gives 6 (§14.2 steps 2 and 4, §14.5 items 1–2 and the lock) | The parse exit leaves the previous namespace, so the dependent recompiles against it, stays unlocked and is regenerated (observed) | RED at the notification, definition, file and `/sig` legs |
| SL-3 | Extend `watch_cascade_failed_importer_locked_until_import_is_fixed` (FL-3, type failure of a dependency). Between the failing and fixing saves of `mymod.cl`, no `[errors: user.cl]` or `[updated: user.cl]` appears. The definition refusal names `mymod.cl` and the save remedy. The existing legs stay | The dependent is recompiled, fails and is reported (observed) | RED at both new legs |
| SL-4 | Extend `watch_qualified_type_dependent_locked_until_its_module_compiles` (FQR-2): no `[errors: user.cl]` or `[updated: user.cl]` between the failing and fixing saves of `lib.cl` | The "not recompiled" cut covers `import` edges but not qualified-reference edges | Expected RED. If GREEN, report the output to QA; do not force a RED |
| SL-5 | Extend `watch_fix_of_dependency_failed_in_session_recompiles_its_dependents_control`: between the failing and fixing saves of `base.cl`, no notification names `lib.cl` or `user.cl`. The cut is transitive | Only direct dependents are cut | Expected RED |
| SL-6 | Two failures. `user.cl` imports from `a.cl` and `b.cl`. Save both with type errors: the expression refusal names `a.cl` and `b.cl`. Fix `a.cl`: `(defn h [] 2)` is still refused, and the refusal names `b.cl` and not `a.cl`. Fix `b.cl`: `(g)` evaluates and `(defn h [] 2)` is accepted (§14.5: released only when no module stands failed). Extension (LQ-1 answered): between the fix of `a.cl` and the fix of `b.cl`, no `[errors: user.cl]` or `[updated: user.cl]` appears, because `user` still waits on `b` | The lock tracks the latest failure, so the first fix releases it. The refusal names one file | RED at the naming legs (observed); the lock legs are expected GREEN |
| SL-7 | `/mod` load failure. `bad.cl` fails to typecheck, and `user.cl` holds `(defn g [] 1)`. `/mod bad`, then `/mod user`: `(defn h [] 2)` and `(g)` are refused; the refusal names `bad.cl`; `user.cl` is byte-identical. A fixing save of `bad.cl` releases: `(g)` gives 1 and the definition is accepted (§3.9, §14.5) | A failed `/mod` load is reported but leaves no failed module (observed) | RED at every refusal leg |
| SL-8 | Rewrite `persist_startup_load_failure_reaches_prompt_blocks_then_repairs` as the startup lock. `seeded_broken_session`: the load error is reported, and a prompt is reached. `(good 1)`, the same-name `(defn broken [] 2)` and the other-name `(defn other [] 3)` are all refused; the refusal names `user.cl` and the save remedy; and a snapshot shows `user.cl` byte-identical to the seed. A compiling save of `user.cl` (good and `(defn broken [] 2)`) gives `[updated: user.cl]`; then `(broken)` gives 2, `(good 1)` gives 11, `(defn other [] 3)` is accepted, and `user.cl` holds each name once (§15.2.3, §14.5) | The at-prompt repair still admits a definition (observed). The lock refuses only same-name definitions | RED at the refusal and file legs |
| SL-9 | Rewrite `persist_startup_failed_source_survives_reset_then_other_definition` as "a command does not release the lock". `/reset` reaches its handler; `(defn other [] 3)` is then refused, and `user.cl` is byte-identical. Keep its `// defect: class=release-path-bypass` line: the class names this sibling face | `/reset` clears the error set or its carrier | RED (the definition is admitted today) |
| SL-10 | Extend `persist_mod_definition_keeps_dependency_source_failed_at_startup` (M1). In both legs, before `/mod lib`, `(defn h [] 2)` in `user` is refused, `user.cl` is byte-identical, and the refusal names `lib.cl` (§14.5 startup trigger, §15.2.3) | A startup-failed dependency locks only itself (observed) | RED in the startup leg; the in-session leg expected RED only at naming |
| SL-11 | Extend `watch_qualified_caller_fails_on_removed_callee_until_it_is_restored` (FQR-1). The definition refusal names `user.cl`, the dependent that failed, and the save remedy | The refusal names the changed file `lib.cl`, which compiled | RED (no file is named today) |
| SQ-1 | `/quit` while locked. Fixture: `math.cl` saved with a type error, then `(f)`, then `/quit`. The exit status is 0; stderr has no `type mismatch`; stdout has no text after the last prompt (§0.1) | Session end propagates the failure to the exit status and reprints it (observed) | RED |
| SQ-2 | EOF while locked by the entry's own failure. `user.cl` saved as `(defn g [] (undefined-name 1))`, then `(g)`, then end of input. The exit status is 0, and stderr has no `undefined-name` (§0.1) | Only `/quit` was corrected, or only dependency failures | Expected RED (the `/quit` form of this fixture exits 1) |

### Rewrites, retirements and re-citations (`test`)

- **Retire** `persist_startup_failed_source_retained_until_same_name_repair_neg`.
  §15.2.3 no longer retains failed source, and SL-8 carries its refusal and
  file legs.
- **Retire** `persist_startup_degraded_entry_repairs_at_prompt_without_dependency_change_control`.
  It asserts the at-prompt repair that §15.2.3 now forbids. SL-8 covers a
  startup lock with no dependency change.
- **Keep** `persist_dependency_change_locks_startup_degraded_entry_until_its_save_compiles`.
  Its legs conform. The entry is locked from startup; the save of `lib.cl`
  rebuilds it, and it fails again. Re-cite it; drop its reference to the
  retired control; consider renaming it to say the entry stays locked.
- **Keep, re-cite:** RB-3, RB-4, FL-1, FL-2, FQR-1, FQR-2, M1 and FL-3. Their
  legs conform to the session lock. Replace "§14.5 item 5" with "§14.5
  (session lock)" in every `// spec:` line (11 in `tests/repl_persist.rs`).
  Correct comments that give the old mechanism: FL-3's "itself locked"; FQR-2's
  "locks it"; M1's "locks the module"; the startup banner comment ("repair and
  failed-source retention").
- **Unchanged:** the ACT-1011 chain and own-source cells. Their legs conform:
  a startup failure locks the session, and the dependency's save rebuilds the
  dependents. `watch_imported_type_field_reorder_fails_requiring_restart` and
  `watch_type_error_reload_of_imported_module_blocks_without_hanging` also
  conform; the dependent is no longer scheduled, which removes the hang's
  path, and the cells remain safety fences.

### Module evidence (`dev`, `src/`)

Write each unit RED first.

- **One admission gate.** Every code turn passes one predicate: the session
  is locked when the error set is non-empty. That covers REPL turns of every
  kind (expression, `defn`, `deftype`, `deftrait`, `impl`, `defmacro`,
  `import`, `export`, `mod`, `begin`), and the agent's submit and document
  edits.
  - Rows: refused when the failed module is the current module, another
    module, or a dependency; admitted when the error set is empty.
  - Slash commands are dispatched while locked.
  - The startup repair carve-out (`is_repair_definition_turn`) no longer
    admits a definition.
  - Extend `agent_writes_refused_before_consent_in_restart_required_module`
    with a failure in another module. It is feature-gated, so its execution
    must be allocated with the agent lane.
- **Regeneration.** `regenerate_backing_file` writes no module's file while
  the session is locked, not only the failed module's.
- **The error set's writers.** Each trigger adds the module: a parse failure,
  a typecheck failure, a §14.8 refusal, a dependent failing under step 4,
  startup (the entry and a dependency), and a failed `/mod` load.
  - Parse: extend `reload_replaces_declaration_records_and_failed_reload_clears_them`
    with a parse-error leg (ACT-1044). It leaves no record of the displaced
    declarations, so it also covers the entry face.
- **Release.** The lock releases exactly when the error set empties.
  `/reset` and `/mod` do not release it. Extend
  `restart_required_stands_until_a_successful_reload` to two failed
  modules, where fixing one keeps the lock.
- **Reload plan.** A plan whose changed module fails contains none of its
  transitive dependents, including dependents reached only by qualified
  references. A plan whose changed module compiles orders its dependents
  topologically, beside `reload_plan_orders_qualified_dependent_after_its_dependency`.
  A dependent with a second dependency still standing failed waits (LQ-1).
- **Refusal text.** Rows for one and two failing files, each named by file,
  and the remedy for each cause. For §14.8, the remedy is the restart or a
  save with the live structure.
- **Exit status.** Pin, at the seam that decides the REPL's exit status,
  that session end returns success with a non-empty error set and writes
  nothing. If that seam is not unit-reachable in `main.rs`, say so; SQ-1 and
  SQ-2 are then the lowest layer.
- **Re-cite** the `// spec:` lines that name "§14.5 item 5" in
  `src/session_v4/persistence_tests.rs` (six) and `src/agent/pull.rs` (one),
  and the "Degraded startup load" section of `src/AGENTS.md`.

### Inputs for `design`(int) — resolved

[REPL lifecycle §1.3.1](../../design/int/repl-lifecycle.md#131-session-lock)
and `design/int/session-persistence.md` now describe the session lock. The
failed-form record is removed: no repair at the prompt, no failed-form
record.

### Boundary questions — answered by §14.5

- **LQ-1. Mixed dependencies.** A module with any dependency standing failed
  waits until every such dependency compiles, and a save of its own file
  waits if one of its saved dependencies stands failed. SL-6 carries the
  leg.
- **LQ-2. Slash commands that evaluate.** `/mem EXPR`, `/time` and
  `/run-tests` are refused as code turns, and an incomplete form pending at
  EOF is dropped unevaluated. Evidence is
  [reconciled below](#lq-2-legs--reconciled-with-145).
- **LQ-3. Dependents at startup.** The dependents of a module that failed
  at startup wait. They are pending, not failed, so the refusal names only
  the module that failed.

### `--test` and the §0.7 environment

- **No cell is allocated.** Both knobs are read once, from the process
  environment, by process-global readers with no mode input:
  `cranelisp-backend/src/compiler/control_flow/sparkability.rs`
  (`CRANELISP_NO_LENIENT`) and `cranelisp-intrinsics/src/ivar.rs`
  (`CRANELISP_SPARK_BUDGET`). `--test` runs in the same process as the other modes.
  `src/` spawns only linker tools and the `/sh` shell. The knobs are semantically
  invisible, so an e2e cell could observe them only through timing or the
  internal `CRANELISP_SPARK_STATS` line. Neither is an acceptance observable.
- **Grade: asserted, with a named falsifier.** It is refuted by a `--test`
  run under `CRANELISP_NO_LENIENT=1` whose `CRANELISP_SPARK_STATS` line
  reports spark spawns, or by a process spawn or mode-conditioned read on the
  `--test` path. §0.7 has no cell in any mode; this change adds no new debt.

### Residuals, not allocated

- **A cached object compiled with lenient evaluation may be served to a
  `CRANELISP_NO_LENIENT=1` run.** The object-cache key showed no
  environment input in a search of `src/cache/`. This is unverified: the
  probe `.local/qa-s122-6b-lock/lenient_cache.sh` was not run. It is a <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  lead for intake, not part of this change.
  - Falsifier: a cached `--run` under `CRANELISP_NO_LENIENT=1` prints no
    spark-stats line, as the `--no-cache` control does.
- **A save during an evaluation** is still without a cell (§14.2).

### Gate

- Every SL and SQ leg is observed RED for its recorded reason, then GREEN.
  Legs expected GREEN before the fix are recorded with their output.
- Retirements and rewrites land in the same change-set as the correction.
- The §14.8, FL, FQR, ACT-1011 chain and watch-hang cells stay GREEN.
  Changes to the scheduler, worker or reload plan also need RB-5 and the
  watch-hang cell to pass 15 consecutive runs.
- One full `cargo nextest run --no-fail-fast`, in which every RED traces to
  an open filing.
- QA then restores the §0.1, §14.5, §14.6, §15.1 and §15.2.3 bands.

### Handoff to `test`

1. Author SL-1 to SL-11 and SQ-1 to SQ-2, with the rewrites and
   retirements above. Each cell gets a `// spec:` line for the sections
   cited.
2. SL-2 carries
   `// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs::rebuild_from_file found=S122 owner=/dev`.
   SL-9 keeps its existing line. The other cells are requirement cells
   for the 2026-10-01 rulings and carry none.
3. Report each pre-fix outcome, with the test source hash.

### Review findings 1–3 — e2e allocation (2026-10-01)

**Basis.** The source is review findings 1–3 (required) in
`.local/s122-6a/review4-result.md`. The rulings are <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
[int §6.12](../../design/int/int.md#612-the-implicit-prelude-dependency)
"Refusal by a failed prelude", and
[REPL lifecycle §1.2](../../design/int/repl-lifecycle.md#12-poll-and-reload)
"Refused by a later member" together with
[§1.3.1](../../design/int/repl-lifecycle.md#131-session-lock) Set sites and
Invariants. QA reran the review's probes and added its own against one copy
of `target/debug/cranelisp` (sha256 `5dddfaf4…`, built 2026-10-01 22:03, <!-- doc-check: literal reason="Build output path named on purpose" -->
before the rulings were implemented). The scripts are in
`.local/qa-s122-6b-lock2/`: `probe.py` (the review's cases), `restart_prelude.py` <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
and `parse_faces.py`. Each run's output is in `observed*.txt` there. QA ran no
Cargo.

**Judgment: ready.** The rulings determine every observable below. QA's
probes found a further face, PF-1. It needs a `design`(int) ruling on its
mechanism, but its cells follow from §14.5 and do not wait for that ruling.

#### Observed before the fix

| Probe | Observed | Requirement |
|---|---|---|
| In session, project `prelude.cl` saved so that it does not parse, and separately so that it does not typecheck | `[errors: prelude.cl]`, then `[errors: user.cl] … undefined variable: inc1`; the refusal names both files | §14.5: a waiting dependent is not reported; spec §8.8.1 |
| The same shape through `(import [lib [inc1]])`, parse failure | only `[errors: lib.cl]`; the refusal names `lib.cl` | — (conforms) |
| `b.cl` stands failed; one `/sh` turn writes `a.cl` (newly importing `b`) and a fixed `b.cl` | `[errors: a.cl]` carrying `b`'s stale error, then `[updated: b.cl]`; `(g)` and `(defn h [] 1)` are refused, naming `a.cl` | §14.5 release, §14.6 |
| A restart on those saved files | `(g)` gives 4 | — (conforms; the parity anchor) |
| A save of `user.cl` newly imports `n.cl`, which fails to typecheck | `[errors: user.cl] … dependency 'n' failed`; the refusal names `user.cl` | §14.5 names the failing file; §1.3.1 second invariant |
| Then a save of `user.cl` drops the import | `[updated: user.cl]`; the session unlocks; `(defn h [] 2)` is accepted; `(n/nx)` reports `n`'s error | §14.5: `n` still stands failed |
| Restart with `prelude.cl` failing to typecheck | before the banner, only `[errors: prelude.cl]`; the refusal names `prelude.cl`; `user.cl` is unchanged; the fixing save gives `[updated: prelude.cl]` and `[updated: user.cl]`, and `(g)` gives 3 | — (conforms) |
| Restart with `prelude.cl` failing to parse | `[errors: user.cl]`, carrying the prelude's parse error; the refusal names `user.cl` | §14.5 (PF-1) |
| Restart with an explicitly imported `lib.cl` failing to parse (control) | the same: `[errors: user.cl]`; the refusal names `user.cl` | PF-1 is not specific to the prelude |
| A save newly imports `n.cl`, which fails to parse | `[errors: user.cl] … module 'user' failed: parse error`; the refusal names `user.cl` | PF-1 |
| `/mod m`, where `m.cl` imports `n.cl`, which fails to parse | the refusal names `m.cl`. Type twin: it names `n.cl` | PF-1 |

#### Conditions (new cells, `test`)

All are acceptance evidence, in `tests/repl_persist.rs` unless `test` chooses
another REPL file. Each RED leg must be observed RED, for its recorded reason,
before `dev` starts.

| ID | Condition | Plausible wrong outcome | Before the fix |
|---|---|---|---|
| RF-1 | Failing project prelude, in session. `prelude.cl` is `(defn inc1 [x] (primitives/add-i64 x 1))` and `user.cl` is `(defn g [] (inc1 1))`; `(g)` gives 2. Save `prelude.cl` failing, in two legs: an unclosed form (parse) and `(primitives/add-i64 x "a")` (type). Before the fixing save, `[errors: prelude.cl]` appears, and no `[errors: user.cl]` or `[updated: user.cl]` appears. `(g)` is refused, and the refusal names `prelude.cl` and not `user.cl`. Then the fixing save `(defn inc1 [x] (primitives/add-i64 x 2))` makes `(g)` give 3. A control leg from the same builder reaches `inc1` through `(import [lib [inc1]])`, with `lib.cl` failing to parse (int §6.12; §14.5; spec §8.8.1) | The wait skips the implicit edge, so `user` compiles against the prelude's fresh, empty table, fails on `inc1`, and is reported and named (observed) | RED at the notification and naming legs of both failing legs; the control is expected GREEN |
| RF-2 | Failing project prelude, at startup. The fixture is RF-1's, with `prelude.cl` failing to typecheck when the session starts. Before the banner, only `[errors: prelude.cl]` appears, with no `[errors: user.cl]`. `(g)` and `(defn h [] 2)` are refused, each naming `prelude.cl` and not `user.cl`, and a snapshot shows `user.cl` byte-identical. The fixing save of `prelude.cl` makes `(g)` give 3, and `(defn h [] 2)` is then accepted. A second leg starts with `prelude.cl` failing to parse (PF-1) (int §6.12, "at a fresh load"; §14.5, startup trigger and dependents at startup; §15.2.3) | The injection refusal is realised only at a reload, so a restart and the session end differently. Or a parse failure is attributed to the entry (observed, PF-1) | Type leg: expected GREEN (observed conforming); it is the safety fence for the fresh-load half of the injection change. Parse leg: RED at the notification and naming legs |
| RF-3 | One save repairs a failed module and makes another import it. `a.cl` is `(defn ax [] 1)` and `b.cl` is `(defn bx [] 2)`. `user.cl` imports `ax` and `bx` and defines `(defn g [] (primitives/add-i64 (ax) (bx)))`; `(g)` gives 3. Save `b.cl` as `(defn bx [] (undefined-name 2))`: the precondition is `[errors: b.cl]`. Then one `/sh` turn writes both `a.cl` as `(import [b [bx]]) (defn ax [] (bx))` and `b.cl` as `(defn bx [] 2)`. **Fixture property:** both writes must land before a single poll. Then that save's output holds `[updated: a.cl]` and `[updated: b.cl]` and no `[errors: a.cl]`; `(g)` gives 4; and `(defn h [] 1)` is accepted. The control is a session started on the saved files, in which `(g)` gives 4 (§14.5 release, §14.6; REPL lifecycle §1.2, Refused by a later member) | `a` is classified as failed by `b`'s refusal during the pass and is never re-attempted, so the lock is false and names a file that compiles (observed). Or the deferred `a` is reported twice | RED at the no-`[errors: a.cl]`, `[updated: a.cl]`, `(g)` and definition legs; the control GREEN. The twin in which `b` still fails is a module row (REPL lifecycle §1.3.2) and has no cell here |
| RF-4 | A newly loaded module that fails. `n.cl` is `(defn nx [] (undefined-name 1))` and `user.cl` is `(defn g [] 1)`. Save `user.cl` as `(import [n [nx]]) (defn g [] 1)`. No `[errors: user.cl]` appears; `(g)` is refused, naming `n.cl` and not `user.cl`. Save `user.cl` as `(defn g [] 1)`, which drops the import. `(g)` and `(defn h [] 2)` are still refused, naming `n.cl`, and a snapshot shows `user.cl` exactly as saved. Save `n.cl` as `(defn nx [] 5)`: `(g)` gives 1, `(defn h [] 2)` is accepted and `(n/nx)` gives 5. A parse leg starts with `n.cl` as `(defn nx [] 1` and asserts the first save's legs (PF-1) (§14.5; REPL lifecycle §1.3.1, Set sites) | The importer stands failed with `n`'s error while `n` is unrecorded (observed). The session unlocks while the scheduler holds `n` `Failed` (observed; this is the falsifier of §1.3.1's second invariant) | RED at the naming and still-locked legs, in both legs |

RF-4 does not assert whether the save that loads `n` prints
`[errors: n.cl]` (LQ-4 below). No cell asserts that a restart releases `n`.
The ruling states that, but no requirement does.

#### PF-1 — a dependency that fails to parse is attributed to its importer

- **Faces.** All were observed on the binary above:
  - at startup, the entry `user.cl` is reported and named, carrying a
    parse failure of `prelude.cl` or of an imported `lib.cl`;
  - at a reload that newly loads the module, the importer is named:
    "module 'user' failed: parse error";
  - at `/mod`, the target is named.
- **Control.** In each face, a type twin differs only in the stage of the
  failure, and it names the failing file: startup with `prelude.cl`, SL-10's
  startup dependency, and `/mod`. The reload twin is review finding 3.
- **Requirement.** §14.5: the refusal names the failing files, and the
  dependents of a module that failed at startup wait (LQ-3). An in-session
  parse failure of a module that is already loaded conforms (SL-2, and
  RF-1's control).
- **Mechanism: hypothesis; attribution provisional.**
  - The dependency's parse failure is raised inside its importer's load,
    before the dependency registers. The scheduler then holds no `Failed`
    state for it, and the failure becomes the importer's own.
  - §1.3.1 provides for an unregistered entry and an unregistered `/mod`
    target, but not for an unregistered dependency. The ruling for finding 3
    ("modules newly left `Failed`") therefore does not reach this case.
  - It is not the static import-closure walk, which treats an unparseable
    file as an edge-free leaf (`static_import_closure` in
    `src/process_form/dependency.rs`).
  - The control was observed at the diagnostic, not at the scheduler.
  - **Falsifier:** after the parse failure, the scheduler holds the dependency
    `Failed`. The seam is then classification, not registration.
- **Route.** `design`(int) rules, synchronously in this wave through
  `sprint`, where a non-entry module's parse failure before registration is
  recorded. `dev` then adds one module row for each set site the ruling
  names. RF-2's and RF-4's parse legs carry the e2e. The `/mod` face gets a
  module row only, unless the ruling routes `/mod` away from the shared
  failed-load record.

#### LQ-2 legs — reconciled with §14.5

- **SL-1 `/mem EXPR` and `/time EXPR` legs: conform.** §14.5 refuses "a slash
  command that evaluates code, such as `/mem EXPR`, `/time` or `/run-tests`".
  These legs are refused, the refusal names `lib.cl`, and no value appears.
  SL-1's `/sig g` and `/help` controls carry "other slash commands remain
  available".
- **`/run-tests`, `/run-all-tests` and `/mem` without an expression: no
  cell.** The admission classification is one exhaustive match with no
  wildcard arm (REPL lifecycle §1.3.1), so an unclassified command does not
  compile. The admission module row then pins each variant's class. An e2e
  cell for each variant would repeat that table, and it would discriminate
  no further wrong outcome.
- **`eof_while_locked_drops_pending_form_unevaluated`: conforms** to §14.5
  ("an incomplete form pending at EOF is dropped unevaluated, and the
  process exits as §0.1 states"). Its leg "no value and no diagnostic after
  the last prompt" discriminates only because the unlocked twin shows that
  diagnostic, and `tests/repl_negative.rs::parse_error_unclosed_paren_neg`
  is that twin. Its comment still cites the closed FIXME 0142; that comment
  is `test`'s.
  - `test` reports this cell's pre-fix outcome. If it was not observed RED,
    the unlocked twin is the detection evidence, and the report says so.

#### Question for `spec` (not blocking; no condition encodes it)

- **LQ-4. A newly loaded module that fails.** §14.2 step 5 and §14.3 notify
  each recompiled module. Under the ruling, the importer waits silently and
  `n` is loaded, not recompiled. Unless `n` is reported, the save shows
  nothing, and the user first learns of the failure from a refusal. QA's
  reading is `[errors: n.cl]` with `n`'s error.

#### Gate (additional)

- Every RF and PF-1 leg is observed RED for its recorded reason, then GREEN.
  Legs expected GREEN are recorded with their output.
- **The cycle exception stays GREEN.** Its safety fences are:
  - `tests/repl_persist.rs::prelude_save_importing_module_without_opt_out_neg_refused_as_cycle_like_restart`;
  - `prelude_save_exporting_x_neg_refused_as_cycle_like_restart`;
  - `prelude_save_calling_x_qualified_neg_refused_as_cycle_like_restart`;
  - `mod_prelude_import_of_module_without_opt_out_neg_refused_as_cycle`;
  - `tests/spec_08_modules.rs::prelude_dependency_without_opt_out_neg_rejected_as_cycle_in_every_mode`.
- The executor's follow-on change is a scheduler or reload-plan change, so
  RB-5 and the watch-hang cell must pass 15 consecutive runs.
- One finding-scoped re-review then covers findings 1–3 and PF-1.

#### Handoff

- **`test`:** author RF-1 to RF-4 and the SL-6 extension. Each new cell gets
  a `// spec:` line naming the sections cited. Report each pre-fix outcome
  with the test source hash. The RF cells and the PF-1 legs are requirement
  cells for the 2026-10-01 rulings and carry no `// defect:` line.
- **`design`(int):** rule on PF-1's mechanism, and route LQ-4 to `spec`
  through `sprint` if the design finds the spec silent.
- **`dev`(src):** add the module rows of REPL lifecycle §1.3.2 for findings
  1–3, and the PF-1 rows once the ruling lands. Findings 4–5 are advisory
  and stay `dev`'s.

### Review re-check R1–R3 — e2e allocation (2026-10-02)

**Basis.**

- **Findings.** R1–R3 of the finding-scoped re-check,
  `.local/s122-6a/review5-result.md`. The review's probes are <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `.local/review-s122-lock/probe2.py`. They ran on the binary built <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  2026-10-01 22:50, which is not retained. Their outputs survive only as
  quoted in the result.
- **Rulings.**
  - [REPL lifecycle §1.2](../../design/int/repl-lifecycle.md#12-poll-and-reload),
    Content hash: R1 and R3.
  - [§1.3.1](../../design/int/repl-lifecycle.md#131-session-lock), PF-1
    Spans: R2.
- **QA probes.** QA ran `.local/qa-s122-6b-lock3/probe.py` against a copy of <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  the current binary (sha256 `cdd2ea42…`, built 2026-10-02 06:17). That build
  includes `dev`'s edits for R1–R3 in `src/watch.rs` and
  `src/process_form/dependency.rs`. The output is in `observed.txt` there.
  QA ran no Cargo.

**Judgment: ready.**

- Every condition below follows from
  [§0.5.5 rule 4](../../repl/spec/00-cli-invocation.md),
  [§14.3, §14.5](../../repl/spec/14-file-watching.md) and
  [§5.1 item 2](../../repl/spec/05-error-presentation.md) ("the source
  location").
- Every leg conforms on `cdd2ea42`.
- **Limit: no new cell can be observed RED by its own run,** because the fix
  was built before the cells. Each row names the recorded pre-fix output its
  legs discriminate. That is detection by recorded output. It is not an
  observed RED, and `test` must not report one.
- **R3's authority.**
  - The source is §14.5's first trigger, "the saved file does not parse",
    with the user's 2026-10-01 ruling that an uncompilable file change locks
    the session. A file that cannot be read cannot be parsed.
  - §14.5 names an unreadable file only in the startup trigger. A
    meaning-preserving request to name it in the save trigger as well goes
    to `spec` through `sprint`. It does not block, and no condition depends
    on it.
- **Deletion is out of scope.** The user's question about deleting a loaded
  file is open, and no condition here encodes an answer.
  `src/watch.rs::unreadable_save_is_a_change_once_and_a_deleted_file_is_none`
  pins the design's interim rule in its delete leg. That leg moves with the
  answer.

#### Conditions (`test`)

All are acceptance evidence. `test` chooses each file: `tests/repl_persist.rs`
for the REPL rows, and `tests/cli_missing_entry.rs` or a module-load batch
file for the others.

| ID | Condition | Plausible wrong outcome | Detection |
|---|---|---|---|
| R1 | Authored: `tests/cli_missing_entry.rs::repl_unreadable_entry_first_readable_save_releases_lock`. Its legs stand | — | Observed RED by `test` on 2026-10-02. It conforms on `cdd2ea42` (QA probe `r1-entry-fix`) |
| UR-1 | Mid-session unreadable save (R3). `user.cl` is `(defn g [] 1)`, and `(g)` gives 1. A save writes `(defn g [] 1)\n\377\n`, and that save's output holds `[errors: user.cl]`. `(defn h [] 2)` and `(g)` are refused, each naming `user.cl` and the save remedy. A `/sh cp` snapshot equals the unreadable bytes. A readable save `(defn g [] 3)` gives `[updated: user.cl]`. Then `(g)` gives 3, and `(defn h [] 2)` is accepted (§14.5: save trigger, lock and release; §15.1) | The watcher takes the unreadable save for a deleted file. Nothing is reported or locked, and the definition regenerates `user.cl` over the user's bytes (observed). The release leg catches an over-correction: an unreadable state stored so that the readable save is absorbed, which is R1's face in mid-session | Review probe `entry-utf8-mid`: no report, and `user.cl` became `(defn g [] 1)\n\n(defn h [] 2)\n`. That fails the `[errors:]`, refusal and snapshot legs |
| RS-1 | `--run`, parse failure at a non-zero offset (R2). `lib.cl` is `(defn a [] 1)`, a blank line, then `(defn inc1 [x] (primitives/add-i64 x 1)` unclosed on line 3. `user.cl` has two comment lines, `(import [lib [inc1]])` and a `main` calling `inc1`. The run exits 1, and the stderr location prefix is `lib.cl:3:` (§5.1 item 2) | The parse span is zeroed: `lib.cl:1:1 … parse error at 0..0` (observed) | Review probe `run-lib-parse-line3` (same fixture) |
| RS-2 | `--run`, read failure (R2). `lib.cl` is `(defn inc1 [x] 1)\n\377\n`, and `user.cl` is as in RS-1. The run exits 1. The location prefix is `lib.cl:1:1:`, an empty span at the file's start, and stderr does not contain the import's span in `user.cl`, `23..33` | The loader's import span is carried into `lib.cl` (observed: "at 23..33") | Review probe `run-lib-utf8` (same fixture) |
| RS-3 | `--run`, type failure. `lib.cl` is one comment line, then `(defn inc1 [x] (primitives/add-i64 x "a"))`. `user.cl` is as in RS-1. The location prefix is `lib.cl:2:` | A typecheck error carries no file, so it is reported in `user.cl` with `lib.cl`'s offsets (observed: `user.cl:1:16`) | Review probe `run-lib-type`, on an unpadded fixture. The file prefix discriminates either way |
| RS-4 | A code turn that qualifies into an unparseable module (R2). `n.cl` is a comment line, then `(defn nx [] 1` unclosed, and `user.cl` is `(defn g [] 1)`. `(n/nx)` reports an error that names `n.cl` and is not located `at 0..0`. Then `(g)` gives 1, because a code turn's failure does not lock the session (§5.1 item 2; §14.5, triggers) | `parse error at 0..0`, with no file named (observed). Or an over-correction makes the code turn's failure lock the session | Review probe `qual-parse` (unpadded): the file leg and the span leg both discriminate. The `(g)` leg is a control, observed conforming by review choice 3 |
| RF-4+ | Extend both RF-4 cells (`watch_save_newly_loading_failing_module_names_it_until_its_own_save_compiles` and `watch_save_newly_loading_unparseable_module_names_it_not_the_importer`), through `check_newly_loaded_failure_named`. The save that newly loads `n` prints `[errors: n.cl]`, and its block carries `n`'s own error: `undefined-name` in the type leg and `unclosed` in the parse leg (§14.3, "a save that newly loads a module whose file fails to compile"). Drop the comment sentence that says this is not asserted | The importer is reported instead, or nothing is reported (LQ-4) | QA pre-fix outputs on `5dddfaf4…`: `.local/qa-s122-6b-lock2/observed.txt` (`newly-loaded`) and `observed-parse-faces.txt` (`reload-newly-parse`) show `[errors: user.cl]` only | <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
| LK-1 | `--link`, rule 4. `user.cl` is not valid UTF-8, and the run exits 1 with a located error naming the file (`names_unreadable_entry`; §0.5.5 rule 4) | `--link` reads the entry through its own path, which discards the read error | None before the fix: no `--link` pre-fix run exists. The `--run` twin was observed RED on `5dddfaf4…` with the same predicate. **Falsifier:** a read of the entry on the `--link` path that is not `register_entry_module`'s |

#### Not allocated

- **Permission denied.** A mode-000 file takes the same `Err` arm as invalid
  UTF-8, both in `observe` (`src/watch.rs`) and in the entry read. A test
  run as root can read a mode-000 file, so a cell would pass falsely there.
  The review probed the face in `--run` and the REPL, and both conform.
- **The loader's error wrapped once (R2).** No pre-fix text of the double
  wrapper was recorded, so an e2e leg could not show detection. The span
  rule's module row in REPL lifecycle §1.3.2 carries it.
- **The span inside RF-4's `[errors: n.cl]` block (review A2).** It is a
  module row, "Newly failed report (A2)". **Observation:** on `cdd2ea42`
  the block still reads `module error at 0..0: type error at 13..27`, so the
  row has not been realised in that build.
- **R3 for a module other than the entry.** The watcher state is per file,
  and the rebuild's read failure does not depend on the module. The unit row
  `reload_that_cannot_parse_or_read_keeps_nothing_of_the_module` covers it.
  The data-loss sink is regeneration of the current module's file, which
  UR-1 observes.

#### Defect class (R1, R3, ACT-1019)

- **R1 is not `lost-wakeup`.** It has no waiter and no notification, and
  nothing depends on interleaving. `sync_watcher` runs before the poll on
  every turn, so the face is deterministic.
- **QA adds `failure-collapse`** to the vocabulary in `tests/AGENTS.md`. In
  this class, a fallible read maps its failure, at the read site, onto a
  legitimate outcome of the same reader. There are three instances, all
  reads of a source file:
  - ACT-1019: the entry read as empty;
  - R1: an unreadable file treated as not yet watched;
  - R3: an unreadable save treated as deleted.
- **R1's mechanism is confirmed.**
  - **Sibling.** The cell's ill-typed twin and the review's
    `entry-parse-fix` differ from R1 only in whether the file was readable
    when first watched. Both are released by their first save.
  - **Discriminator.** In the review's `entry-utf8-fix-touch`, a
    same-content touch after the first save releases nothing. So the first
    save's hash had become the baseline: the baseline absorbed the change,
    and no event was lost.
  - **Seam.** `src/watch.rs::unreadable_at_first_watch_then_readable_is_a_change`
    calls `watch_file` twice before the poll. `dev` reports whether that
    row was observed RED before the fix.
  - **Refuted if** that row passes against a watcher that stores no state
    for an unreadable file.
- **Notation.**
  - The R1 cell takes
    `// defect: class=failure-collapse locus=src/watch.rs::FileWatcher::watch_file found=S122 owner=/dev`.
    `test` removes the trailing provisional prose. Once `test` observes the
    cell GREEN, it rewrites the "DEFECT (open)" comment in the past tense
    and removes "mechanism hypothesis, not confirmed".
  - UR-1 takes
    `// defect: class=failure-collapse locus=src/watch.rs::FileWatcher::has_content_changed found=S122 owner=/dev`.
  - RS-1, RS-2 and RS-4 are requirement cells. R2 arose and was corrected
    within the uncommitted change-set, so it never shipped.
  - RS-3's face did ship. Its mechanism is the review's source reading,
    unobserved at its seam, so it takes no `// defect:` line. A class would
    assert a mechanism that no one has observed.
  - `fixed=` is added once the closing commit exists.

#### Intake from `test` (2026-10-02)

- **§0.5.5 rule 4 under `--link`:** allocated as LK-1.
- **`tests/spec_12_runtime.rs` banner:** the "NEGATIVE CONTROL
  (prior-binding-stays-serial)" paragraph describes a majority-of-N
  no-speedup control. That control was inverted into a value-equality cell
  with no timing (FIXME 0458), so the paragraph is stale. `test` deletes it.
  The edit is comment-only, and the cell's own comment governs.
- **Class of the R1 RED:** `failure-collapse`, per the defect class above.

#### Gate

- Each new leg passes in `test`'s run. Its report names, for each leg, the
  recorded output above that the leg's assertion rejects.
- R1, ACT-1019's other rule-4 cells, SL-2 and the RF cells stay GREEN.
- R1–R3 close on `dev`'s unit rows and these cells, with no further review
  (review5's own direction).
- QA restores the §0.5.5 rule 4 band, and the §14.3 and §14.5 bands, after
  the W4 full suite.

#### Handoff

- **`test`:** author UR-1, RS-1 to RS-4 and LK-1, and make the RF-4+
  extension, the R1 notation change and the banner deletion. Rewrite SL-2's
  "DEFECT (open)" comment in the past tense (ACT-1044). In the same visit,
  add the staged REPL harness and author IS-1 and IS-2
  ([review N1](#review-n1--a-save-while-idle-at-the-prompt-2026-10-02)), and
  observe their subject legs RED before `dev` starts. Report the test source
  hash. One visit.
- **`dev`(src):** report the pre-fix outcome of the R1 and R3 watcher rows
  and of the R2 span row. Realise the A2 row, or report that it is deferred.
- **`spec`, through `sprint`:** the non-blocking R3 wording request above.

#### Review N1 — a save while idle at the prompt (2026-10-02)

**Basis.**

- **Finding.** N1 (required) in `.local/s122-6a/review6-result.md`. The <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  review's probe is `.local/review-s122-lock/probe3.py`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **QA probe.** QA ran `.local/qa-s122-6b-lock4/probe.py` against a copy of <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  the current binary (sha256 `93f6ab4d…`, built 2026-10-02 07:17). That
  build predates the N1 correction. The output is in `observed.txt` there.
  Each case writes `user.cl` from outside the REPL about 1.5 s after a turn,
  then sends the next line 0.8 s later. QA ran no Cargo.
- **Ruling.** [REPL lifecycle §1.2](../../design/int/repl-lifecycle.md#12-poll-and-reload),
  Poll points ("before each turn is admitted"), and
  [§1.3.1](../../design/int/repl-lifecycle.md#131-session-lock), Write
  chokepoint ("unseen save").

**Classification.**

- **Defect, required: silent loss of user-authored source** in the ordinary
  edit-in-editor workflow. It predates S122. Filed as ACT-1045, now closed
  ([N1 closure](#n1-closure--adequate-2026-10-02)).
- **Requirement.**
  - [§14.2](../../repl/spec/14-file-watching.md): recompilation is eager,
    "as soon as the change is detected", and a reload "runs between turns".
    A save made between turns is therefore reloaded before the next turn
    runs.
  - §14.5: a save that leaves the program uncompilable locks the session,
    and no file is regenerated while it is locked.
  - [§15.1](../../repl/spec/15-session-persistence.md): regeneration writes
    the module's current state, which after a reload is the saved source.
- **Class: `lost-update`,** added to the vocabulary in `tests/AGENTS.md`. A
  definition turn's regeneration writes `user.cl` without comparing the file
  with the state last recorded for it. It then records its own write as the
  watcher's baseline (`update_content_hash`). The poll after the turn finds
  no change, so the save is never reloaded and is already overwritten.
- **Mechanism: confirmed at the regeneration write.**
  - **Sibling.** `idle-readable-then-baddefn` differs from the subject only
    in that its definition fails, so no regeneration write precedes the
    poll. The save is reloaded (`[updated: user.cl]`), `(k)` gives 9, and
    the file keeps the save. The unreadable twin locks and keeps the bytes.
  - **Seam.** The baseline update in `regenerate_backing_file` was read in
    source, not observed at its seam. The observation is consistent with it:
    no notification follows the definition turn, although the save's event
    was queued.
  - **Refuted if** a module row that queues an external change, runs
    `regenerate_backing_file` and then polls reports the change on pre-fix
    code. `dev`'s chokepoint row is at that seam.
- **Where it entered.** The poll ran only after each turn (REPL lifecycle
  §1.2 before the ruling, realised in `src/main.rs::run_repl`), and the write
  chokepoint trusted the recorded state.
- **Why coverage missed it.** No cell saves while the REPL is idle.
  `tests/repl_watch.rs::watch_notification_appears_at_prompt_boundary_not_mid_result`
  saves through a `/sh` turn, and that turn's own poll reloads the save. Its
  §14.2 band nevertheless claimed "a save between turns". QA has narrowed
  that band.
- **Second face: stale evaluation.** The first turn after an idle save runs
  against the module as it was before the save. In
  `idle-unreadable-then-expr`, `(g)` gives 1 although `user.cl` cannot be
  read, and `[errors: user.cl]` follows. The requirement (§14.2) and the
  correction (the pre-turn poll) are the same.

#### Observed before the fix

| Probe | Observed on `93f6ab4d…` |
|---|---|
| `idle-readable-then-defn`: save `(defn g [] 1)` and `(defn k [] 9)`, then `(defn h [] 2)`, then `(k)` | the definition is accepted; no notification; `(k)` is an undefined variable; the file is `(defn g [] 1)\n\n(defn h [] 2)\n` |
| `idle-unreadable-then-defn`: save `(defn g [] 1)\n\377\n`, then `(defn h [] 2)`, then `(g)` | the definition is accepted; no notification and no lock; `(g)` gives 1; the file is overwritten as above |
| `idle-readable-then-baddefn` (sibling) | type error, then `[updated: user.cl]`; `(k)` gives 9; the file equals the save |
| `idle-unreadable-then-baddefn` (sibling) | type error, then `[errors: user.cl]` with the read error; the next definition is refused, naming `user.cl`; the bytes are kept |
| `idle-readable-then-expr` (control) | `(g)` gives 1, then `[updated: user.cl]`; the definition is accepted; `(k)` gives 9; the file holds `g`, `h` and `k` |
| `idle-unreadable-then-expr` (control) | `(g)` gives 1, then `[errors: user.cl]`; the definition is refused; the bytes are kept |
| `idle-readable-then-quit`, `idle-unreadable-then-quit` (controls) | exit 0; the bytes are kept |

#### Conditions (`test`)

Both are acceptance evidence, in `tests/repl_persist.rs` unless `test`
chooses another REPL file. Unlike R1–R3's cells, these can be observed RED:
each subject leg must be observed RED on a pre-fix binary, for the reason
recorded, before `dev` starts. The controls are expected GREEN before and
after the fix.

| ID | Condition | Plausible wrong outcome | Before the fix |
|---|---|---|---|
| IS-1 | Idle readable save, then a definition. `user.cl` is `(defn g [] 1)`, and `(g)` gives 1. After that turn's prompt, the test writes `user.cl` as `(defn g [] 5)\n(defn k [] 9)\n`, then sends `(defn h [] 2)`, then `(k)` and `(g)`. `(k)` gives 9 and `(g)` gives 5. The final file contains `(defn k [] 9)` and `(defn g [] 5)`, and not `(defn g [] 1)` (§14.2, eager and between turns; §15.1). **Control,** from the same builder: the same save, followed by `(defn h [] (undefined-name 2))` in place of the definition. `(k)` gives 9, and the file equals the save byte for byte | The definition's regeneration overwrites the save, and its own write becomes the baseline, so the save is never reloaded (observed). The control rules out a fixture whose save is never written or never delivered | Subject RED at the `(k)`, `(g)` and file legs. Control GREEN (observed) |
| IS-2 | Idle unreadable save, then a definition. The start is IS-1's. After the prompt, the test writes `(defn g [] 1)\n\377\n`, then sends `(defn h [] 2)`, then `(g)`. `[errors: user.cl]` appears; `(g)` is refused, naming `user.cl` and the save remedy; and the final file equals the unreadable bytes (§14.5, save trigger and lock; §15.1). **Control:** the same save, followed by `(g)` and then `(defn h [] 2)`. The definition is refused, naming `user.cl`, and the bytes are kept. The control asserts nothing about the first `(g)` | The definition overwrites the unreadable bytes with regenerated source, and nothing locks (observed) | Subject RED at the `[errors:]`, refusal and file legs. Control GREEN at its asserted legs (observed) |

#### Fixture property and harness

- **Fixture property.** Each save lands after the previous turn's prompt is
  printed, which is after that turn's poll, and before the next line is
  sent. Gate each write and each following line on the prompt, not on a
  sleep. A save made by a `/sh` turn does not satisfy this property.
- **Harness.** The builder sends stdin in one piece, so the REPL is never
  idle. `test` adds a prompt-gated staged REPL to `tests/helpers/e2e.rs`.
  It sends a line, reads to the next prompt, runs a filesystem action in
  the tmpdir, and continues. It uses the sanctioned harness, not a raw
  `Command`. The API's shape is `test`'s.
- **Determinism.**
  - On a pre-fix binary, the subject legs fail whatever the event timing,
    because the user's write precedes the turn's regeneration.
  - On the corrected binary, the asserted legs hold whether the pre-turn
    poll or the chokepoint catches the save. They assume only that the
    save's event is delivered by the following turn, as every watch cell
    does.
  - Legs that need the pre-turn poll to see the event are not asserted
    e2e. Examples are the definition `h` kept, the definition turn itself
    refused, and the first turn observing the rebuilt module. They are
    `dev`'s module rows, where the event can be queued deterministically.

#### Module evidence (`dev`, `src/`)

- The REPL lifecycle §1.3.2 rows "Pre-turn poll (N1)" and "Unseen-save
  chokepoint (N1)", each observed RED before the fix.
- QA asks the pre-turn row to assert two further legs:
  - after an idle readable save, the turn's definition `h` is in the
    session and in the file with the saved `k`;
  - an expression turn after an idle save observes the rebuilt module (the
    second face).

#### Notation, band and gate

- **Notation.** IS-1 and IS-2 carry
  `// defect: class=lost-update locus=src/session_v4/lifecycle.rs::CompilerSession::regenerate_backing_file found=S122 owner=/dev`.
  `fixed=` is added once the closing commit exists.
- **Band.** §14.2's band is narrowed now. QA restores it once IS-1 and IS-2
  pass in the W4 full suite.
- **Gate.**
  - Each subject leg was observed RED with the test source hash, then
    passes. The controls pass both times.
  - The existing watch cells, UR-1 and R1 stay GREEN.
  - The R1–R3 gate's full suite covers these cells.

#### Not allocated

- **`/quit` controls.** They were observed conforming. They discriminate
  nothing beyond the sibling controls.
- **A save during a turn,** which is the chokepoint's race. No e2e trigger
  places the write deterministically inside a turn. `dev`'s chokepoint row
  carries it. It joins the residual "a save during an evaluation" above.

#### N1 closure — adequate (2026-10-02)

- **Judgment: N1 is resolved and its evidence is adequate.** ACT-1045 is
  deleted, and the §14.2 band cites IS-1, IS-2 and the pre-turn row.
- **RED, then GREEN.**
  - IS-1 and IS-2 record their REDs in their source comments: `test`
    observed each subject leg RED on `93f6ab4d…`, with its control GREEN.
  - Both cells and both controls pass in the W4 full suite
    (`.local/s122-w4/nextest.log`, 6601/6628). That suite built the binary <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
    the re-review used (07:43:40, sha256 `d205aad1…`). No `.rs` file under
    `src/`, `crates/` or `tests/` is newer.
- **Module rows.** `regeneration_keeps_an_unseen_save` and
  `the_pre_turn_poll_reloads_an_idle_save_before_the_turn` pass in W4.
  - The second row asserts both legs QA asked for: the saved `k` and the
    turn's `h` are in the file, and `/sig g` and `(k)` observe the rebuilt
    module.
  - Their pre-fix REDs are `dev`'s report, relayed by `sprint`. QA has not
    seen that run's output.
- **Review.** The finding-scoped re-review
  (`.local/s122-6a/review7-result.md`) re-ran `probe3` and found every face <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  conforming. It probed a save during a slow turn, both readable and
  unreadable, and a save to a cache-restored module. It found no other
  writer of a backing file in the REPL. Its advisories (a) and (b) are
  `dev`'s notes and do not affect adequacy.
- **Limit.** The re-review raised N2: a save before the watcher's first
  sight. N2 is a separate defect in the same workflow
  ([intake](#review-n2--a-save-before-the-watchers-first-sight-2026-10-02)).
  N1's evidence does not cover it, because every N1 save landed after the
  first prompt.

### `lenient_vec_map_reduce_parallelizes` — classification (2026-10-01)

- **Report (`test`).** The cell misses its threshold in about 3 of 8 runs at
  light load. Sparks are present, and the ratio is about 0.72–0.74. It is
  the one RED in the run that traces to no filing.
- **This is the falsifier named at the
  [ACT-1037 intake](#act-1037-vec-set-index-guard--adequacy-and-phase-6b-intake-2026-10-01),
  item (b), firing:** a miss without external load is intake.
- **Measurement.** QA ran `.local/qa-s122-6b-pmr/probe.py` on the binary <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  copy above, on 13 cores at a load average of 0.8–1.6, alternating ON and
  OFF over 6 rounds.
  - The cell's program took 51–59 ms ON and 81–88 ms OFF, a ratio of
    0.60–0.70. Every lenient run spawned 14 sparks, and the exit values
    matched.
  - The same program with `work(1)` leaves measures the fixed cost of
    compiling, linking and starting: 41–54 ms in either mode. That fixed
    cost is about 55–60% of the OFF wall-clock. Even a perfect parallel
    speedup leaves a ratio floor near 0.55–0.6, so the 0.7 threshold
    clears it by a few milliseconds. That is inside the run-to-run noise of
    the fixed cost.
- **Sibling control: only the leaf differs, at 10×.** The program took
  179–208 ms ON and 577–772 ms OFF, a ratio of 0.27–0.33. After the fixed
  cost is subtracted, the ratio is 0.21–0.27, about a 4× speedup.
- **Classification: the instrument fails, not the product.** It is a
  maintenance-check failure of the cell's witness, not a §12.4.3 defect.
  - **Mechanism: Amdahl dilution.** The cell's premise, that real parallel
    work dominates the fixed cost, does not hold on this host. The S85
    figure of about 3× was measured with the earlier `fib(35)` leaf. S92's
    re-leaf to `work(30_000_000)` cut the work, and the wall-clock includes
    compilation.
  - **Not measured:** whether S122 raised the fixed cost. No control build
    was run. The repair does not depend on it, because the ratio floor
    nears the threshold at any fixed cost near the one observed.
- **Allocation (`test`, this wave; no action filed).** Follow
  [PLAN](PLAN.md): "widen the separation between regimes before loosening a
  margin".
  - Raise the leaf until the computation dominates the fixed cost. At 10×,
    the measured ratio is about 0.3 against the threshold of 0.7.
  - Keep the threshold, the attempt count, the spawn premise and value
    equality.
  - Scale the result's divisor so that the exit value stays below 256 and
    distinct.
  - Correct the cell's comments: the "~2.8–3.1×" figure and the premise.
  - **Cost.** An OFF run takes about 0.6 s, so four attempts take about 4 s
    at worst. `PMR_VEC` is shared with
    `lenient_vec_map_reduce_prior_binding_result_identical_to_sequential`,
    which asserts value equality only and gains about 1 s.
  - **Completion.** Eight isolated runs and one full suite are all GREEN.
- **State (2026-10-02).** The repair landed: the leaf is `300000000`, and
  the comments cite the S122 ratio. The cell passes in the W4 full suite.
  QA has not seen a record of the eight isolated runs.

## Phase-6b intake: review N2 and the W4 suite (2026-10-02)

### Review N2 — a save before the watcher's first sight (2026-10-02)

**Basis.**

- **Finding.** N2 (required) in `.local/s122-6a/review7-result.md`, with the <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  review's probe `.local/review-s122-lock/probe7.py`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
- **QA probe.** QA ran `.local/qa-s122-6b-n2/probe.py` against <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  `target/debug/cranelisp` (sha256 `d205aad1…`, built 2026-10-02 07:43:40). <!-- doc-check: literal reason="Build output path named on purpose" -->
  That is the N1-corrected binary, and it predates any N2 correction. QA ran
  no Cargo.
  - **Fixture.** `user.cl` holds `(defn g [] 1)` and a `w` that returns a
    2000-element vector literal. The vector makes the startup compile slow
    enough to widen the window.
  - **Save.** S1 is the same source plus `(defn k [] 9)`.
  - **Turns.** `(defn h [] 2)`, `(k)` and `(defn i [] 3)`, then `/quit`.
- **Ruling.** `design`(int) is ruling the mechanism now.

**Observed on `d205aad1…`.**

| Case | Differs from the subject in | Observed |
|---|---|---|
| `subject` | — (S1 is written 0.30 s after spawn; the first prompt is at 0.48 s) | No notification. Both definitions are accepted, and each prints "changed on disk since the session last read it; it is kept and will be reloaded". `(k)` is an undefined variable. The final file equals S1, with neither `h` nor `i` |
| `after` (timing sibling) | S1 is written after the first prompt | `[updated: user.cl]` before the first turn. `(k)` gives 9, with no warning. The final file holds `k`, `h` and `i` |
| `resave` (seam) | S1 is written again, byte for byte, after the first prompt | The same as `subject`: no notification. The watcher's baseline is therefore S1, not the bytes the session read |
| `newsave` | S2 (S1 plus `(defn m [] 7)`) is written after the first prompt | `[updated: user.cl]`; `(m)` gives 7 and `(k)` gives 9. The final file holds `k`, `m`, `h` and `i`. A different save releases the state |

**Classification.**

- **Defect, required.** It silently loses user-authored definitions, and its
  warning promises a reload that never happens.
  - The session runs on source older than the file, because the save is
    never loaded.
  - Every definition entered afterwards stays in the session only and is
    lost at exit.
  - The state persists until the user makes a save that differs from the
    stuck one.
  - The window is the startup load, and it grows with the project.
- **Filed as**
  [ACT-1046](#act-1046--startup-save-never-reloaded-closed).
- **Requirement.**
  - [§14.2](../../repl/spec/14-file-watching.md): a content change is
    recompiled eagerly.
  - [§15.1](../../repl/spec/15-session-persistence.md): regeneration writes
    the module's current state.
- **Class: `lost-wakeup`,** widened in `tests/AGENTS.md`. The watcher is
  armed after the change it must report:
  - `watch_file` takes its first-sight baseline from the file on disk, not
    from the state the session read (`SharedState.recorded_sources`);
  - the directory watch is added at that moment too, after the save.

  The registration site is `src/watch.rs::FileWatcher::watch_file`, reached
  through `init_watcher` at startup and `sync_watcher` after a turn.
- **Mechanism: confirmed for the baseline; inferred for the event.**
  - **Sibling.** `after` differs only in when the save lands, and conforms.
  - **Seam.** `resave` shows that the watcher's baseline holds S1. The
    warning is the write chokepoint's own output
    (`backing_file_changed_unseen`), so the chokepoint and the watcher
    disagree about the file's last-seen state.
  - **Inferred, not observed:** no OS event is queued for a save made before
    the directory watch is added, because inotify reports only later
    changes.
  - **Refuted if** `resave` reported `[updated: user.cl]`, or if a module
    row that records a read, changes the file and then runs the first
    sight reported the change on current code.
- **Where it entered.**
  - The absorbed save predates S122: the first-sight baseline in
    REPL lifecycle §1.2.
  - The loss of later definitions entered in S122 with the N1 write
    chokepoint (§1.3.1). The chokepoint compares with a second record of
    the same fact, which the watcher never reconciles. Before N1, the next
    definition overwrote the save instead.
- **Why coverage missed it (QA's allocation).** The N1 fixture property
  placed every save after a prompt. The "Not allocated" list named a save
  during a turn, but not a save before the watcher first sees a file. The
  allocation enumerated placements relative to turns, not relative to the
  watcher's registration.
- **Dependency face.** A dependency saved between its `register_dep` read and
  the next `sync_watcher` reaches the same state (review7; not probed by QA).
  `/reset` clears the watcher's baselines (`clear_all`), so `design` should
  check whether it reopens the window.
- **Input to `design`(int), not a ruling.** The subject queues no event (as
  inferred above), so a correction that only seeds the watcher's baseline
  from the recorded state would not reload the subject's save. Reloading it
  needs a comparison at first sight. The e2e condition below discriminates
  that outcome.

#### Conditions (`test`)

Acceptance evidence, in `tests/repl_persist.rs` beside IS-1 unless `test`
chooses another REPL file.

| ID | Condition | Plausible wrong outcome | Before the fix |
|---|---|---|---|
| FS-1 | Save during startup, then definitions. `user.cl` is `(defn g [] 1)` plus a definition slow enough to compile that the startup window is wide (QA used a 2000-element vector literal). The harness writes S1, the same source plus `(defn k [] 9)`, after the entry is read and before the first prompt. Then it sends `(defn h [] 2)`, `(k)` and `(defn i [] 3)`, and exits. `(k)` gives 9, and the final `user.cl` holds `(defn k [] 9)`, `(defn h [] 2)` and `(defn i [] 3)` (§14.2; §15.1). **Control,** from the same builder and bytes: S1 is written after the first prompt, with the same assertions | The save is absorbed into the watcher's baseline and never reloaded, so `(k)` is undefined. The chokepoint keeps both definitions out of the file (observed). The control rules out a fixture whose entry fails to compile or whose save does not define `k` | Subject RED at the `(k)` and file legs. Control GREEN (observed in the `after` case) |

**Fixture property and harness.**

- **Placement.** The save must follow the entry read and precede the
  watcher's first sight. Neither event is observable at a prompt, so
  `Stage::Write` cannot place it. `test` extends the staged harness with a
  write placed after spawn and before the first prompt; the API's shape is
  `test`'s.
- **Why a timed placement is admissible.** A save that lands too early is
  read at startup. A save that lands too late is an idle save, which N1
  reloads. Both are conforming placements. A missed window can therefore
  only let a defective build pass; it never fails a correct one.
- **Margin.** Unloaded, QA measured the first prompt at about 0.5 s after
  spawn with a 2000-element vector. `test` sizes the fixture so that the
  window is at least twice the write delay. The cell should stay within
  about 3 s.
- **Detection.** On the current binary, `test` observes the subject RED at
  its `(k)` and file legs in 5 of 5 runs, with the control GREEN, and
  records the test source hash. A run that is not RED means the placement
  missed; resize the fixture before handing the cell to `dev`.

#### Module evidence (`dev`, `src/`)

`design`(int) names the rows in REPL lifecycle §1.3.2. QA asks them to cover
these legs, each observed RED before the fix:

- the entry is read, its file changes on disk before the watcher first sees
  it, and the next poll reloads the change; then a regeneration writes with
  no warning;
- the same for a dependency read by `register_dep` and first seen by
  `sync_watcher`;
- negative: a file unchanged since its read is not reloaded at first sight.
  A spurious startup reload would also print `[updated:]` in many existing
  REPL cells.

#### Notation, band and gate

- **Notation.** FS-1 carries
  `// defect: class=lost-wakeup locus=src/watch.rs::FileWatcher::watch_file found=S122 owner=/dev`.
- **Band.** The §14.2 band cites ACT-1046 as RED-allocated.
- **Gate.**
  - FS-1's subject is observed RED as above, then passes, and its control
    passes both times.
  - IS-1, IS-2 and the existing watch cells stay GREEN.
  - The rows above pass, and the next full suite includes FS-1.

### W4 full suite — the two unfiled REDs (2026-10-02)

**Basis.** `.local/s122-w4/nextest.log`: 6628 run, 6601 passed, 27 failed. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`sprint` relays that 25 of the failures trace to filed defect guards; QA did
not re-trace them.

The two others failed under a load average of about 11, with another agent
probing at the same time. `sprint` relays that each passed 3 of 3 runs in
isolation.

| Cell | Assertion | Measured |
|---|---|---|
| `concurrency_poll_capacity::distinct_poll_effects_sharing_one_token_share_one_pool_nplus1_parks` | best of 3, `< 2.5·D` (375 ms; D = 150 ms) | 382 ms |
| `concurrency_reactor::two_real_leaves_in_par_overlap_max_not_sum_one_thread` | one run, `< 2 × delay` (200 ms) | 254 ms; exit 200, so both leaves ran |

**Classification.**

- **Neither is a 0694 member or ACT-1025.**
  - 0694's members are other tests: a compile diagnostic, a heap
    corruption, and a reactor panic with "suspended with no armed
    interest". These two cells produce their correct exit values and miss
    only a wall-clock bound.
  - ACT-1025 is an in-process worker module test whose requeue returned
    `false`.
- **The mechanism is the one found for `lenient_vec_map_reduce_parallelizes`
  ([classification](#lenient_vec_map_reduce_parallelizes--classification-2026-10-01)).**
  Each witness's wall-clock includes compiling and starting the child. That
  fixed cost rises with external load, and each bound leaves it a small
  budget: 0.5·D = 75 ms for the poll cell, and one delay (100 ms) for the
  reactor cell.
- **Poll cell: the product overlapped; confirmed by the measurement.** A
  serial run takes at least 3·D = 450 ms. The minimum over three attempts
  was 382 ms, below that floor, so every attempt overlapped. The fixed cost
  was about 82 ms against a 75 ms budget. This is a maintenance-check
  failure of the witness, not a §10.12.4.1 defect.
- **Reactor cell: provisional.** One sample of 254 ms fits overlap with
  154 ms of fixed cost, or serial execution with 54 ms. The sample does not
  discriminate them; the isolated passes favour overlap.
  - **Refuted if** a loaded run that measures the fixed cost alongside, with
    a zero-delay twin, leaves at least 2 × delay after subtracting it.

**Allocation (`test`; no action filed).**

- Apply [PLAN](PLAN.md): "widen the separation between regimes before
  loosening a margin". For each cell, measure the fixed cost with a
  zero-delay twin in the same attempt, and assert the regime bounds on the
  difference. The reactor cell also takes the best of N.
  - Keep the regime thresholds, the exit-value legs and the poll cell's
    parking lower bound.
  - Raising D is an alternative if the twin costs more.
  - This repair also makes the reactor cell self-attributing.
- **Detection.** Run the new witness once against a program that runs
  serially, such as the capacity-1 sibling's shape, and observe that it
  fails the overlap bound.
- **Completion.** Eight isolated runs and one full suite are GREEN.
- **If not scheduled in S122,** QA files the two cells as one action carried
  with this record.
- **State (2026-10-02, final W4).** Both cells pass. Neither has been
  repaired, so the residual stands: under external load either can miss its
  budget again. `sprint` has not scheduled the repair; QA files the carry
  when `sprint` allocates its number.

## Phase-6b final adequacy (2026-10-02)

### Basis

- **Suite.** `.local/s122-w4b/nextest.log` (run `a6e47518…`): 6633 run, <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  6608 passed, 25 failed, 1 skipped. The run compiled the tree it tested.
  No `.rs` file under `src/`, `crates/` or `tests/` is newer than the N2
  re-review's brief (08:41:34). The re-review tested a binary built at
  08:40:47 from the same sources.
- **The 25 failures, re-traced by QA** through each cell's own comment and
  `// defect:` line. All are filed guards, and none is a regression:
  - ACT-1034 ×4, ACT-1035, ACT-0985, ACT-1030 and ACT-0976, named in each
    cell's comment;
  - ACT-1038 ×2 and ACT-1039, the trace cells;
  - ACT-1036, `batch_main_non_io_return_refusal_is_located_at_main`;
  - ACT-1026 ×2 and ACT-1018, named in their filings;
  - nine `unpropagated-panic` cells in `spec_12_runtime.rs` (ACT-1040 and
    ACT-1042), and `uncaught_panic_report_is_not_a_codegen_error_run`
    (ACT-1041).
- **Lib tier.** Every module row passes, including each row cited below.
- **Other lanes (relayed by `sprint`, SPRINT "W4 verification on the final
  Phase-6b tree").** Agent lane 81/81 (`agent-lane.log` checked by QA);
  REPL discovery replay armed and unarmed; 13 showcase demos under
  `DEMO_FAST`; document checker, both spec verifiers, fmt and public-API
  baselines (+0/−0).
- **Review.** N2's finding-scoped re-review,
  `.local/s122-6a/review8-result.md`: N2 resolved; R1, R3 and N1 hold; one <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
  new finding, N3 (below).

### ACT-1046 — startup save never reloaded (closed)

- **Face.** A save landing after the session read a file and before the
  watcher first saw it became the watcher's baseline. It was never reloaded,
  and every later definition was kept out of the file and lost at exit.
- **Resolution.** `SharedState.recorded_sources` is the one record of what the
  session last loaded or wrote. The watcher keeps no baseline and compares
  each candidate, including a file first seen since the last poll, with the
  record ([REPL lifecycle §1.2](../../design/int/repl-lifecycle.md#12-poll-and-reload),
  Content hash).
- **RED, then GREEN.**
  - FS-1 (`watch_startup_save_is_loaded_and_later_definitions_reach_the_file`)
    was observed RED by `test` in 5 of 5 runs on `d205aad1…`, with its control
    GREEN. Both pass in the final W4.
  - `dev` reports `a_save_before_the_watchers_first_sight_is_reloaded` RED on
    its entry leg and `a_cache_hit_restore_records_the_state_it_validated` RED,
    then both GREEN. The reload-read row was already true and serves as a
    control. `dev` rewrote the watcher rows with the fix and proved them by two
    planted faults. These are `dev`'s reports, relayed by `sprint`; QA has not
    seen the runs.
  - The re-review re-ran `probe7` at six delays from 0.05 s to 2.0 s, and every
    run conformed.
- **Limits.** The `register_dep` leg's RED is not separately reported; the
  entry leg and FS-1 discriminate the shared mechanism. The OS-watcher
  failure path (review advisory) is unchanged and already accepted.
- QA deleted ACT-1046; this subsection is its record.

### ACT-1044 — parse-failed reload kept the previous namespace (closed)

- **Face.** A module saved so that it did not parse kept its previous
  namespace. Its dependents recompiled against it, stayed unlocked and had
  their files regenerated.
- **Resolution.** The rebuild prologue settles the module before the parse
  ([s122-closure](../../design/int/s122-closure.md)), under the session lock
  (§14.5).
- **Evidence.** SL-2
  (`watch_parse_failed_dependency_locks_session_without_recompiling_dependents`)
  and the unit row `reload_that_cannot_parse_or_read_keeps_nothing_of_the_module`
  pass in the final W4. SL-2's comment is in the past tense.
- **Limit.** SL-2's own pre-fix run was not recorded. Its detection rests on
  QA's recorded pre-fix probe of the same fixture, which every SL-2 leg
  rejects.
- QA deleted ACT-1044; this subsection is its record.

### ACT-1019 — unreadable entry file (closed)

- **Face.** An entry file that existed but could not be read registered as
  empty. `--run` reported a missing `main`, `--test` found no tests and exited
  0, and the REPL's first definition overwrote the file. R1 (an unreadable
  startup file released only by its second readable save) and R3 (an
  unreadable save taken for a deleted file) were the same class at the
  watcher's reads.
- **Resolution.** A read failure is a located error naming the file in every
  mode ([int §6.1.1](../../design/int/int.md#611-a-missing-entry-source-file));
  the record holds an unreadable state.
- **Evidence.** Every cell passes in the final W4: the `--run`, `--test` and
  REPL cells (observed RED by `test` on `5dddfaf4…`), R1 (observed RED by
  `test`), LK-1 and UR-1 (detection by recorded output only), and the watcher
  and entry-registration rows. `dev` reported the R1 and R3 watcher rows as
  failing first, then passing. The R1 cell carries the `failure-collapse`
  line and a past-tense comment.
- **Limit.** Permission denied has no cell. It shares the read-error arm, and
  a root-run suite would pass falsely.
- QA deleted ACT-1019; this subsection is its record.

### Bands restored

Each restoration cites cells that pass in the final W4:

- **CLI:**
  - §0.1 is `[Tested]`, with SQ-1 and SQ-2 on the exit-status sentence;
  - §0.5.5 rule 4 cites the four mode cells and R1.
- **Slash commands:** §3.1's locked-command sentence and `/quit` row, and
  §3.9's failed-`/mod` sentence.
- **§14.2:**
  - step 4 cites SL-2 to SL-6;
  - the first-sight clause cites FS-1 and its unit rows;
  - the heading no longer cites ACT-1046.
- **§14.3:** the newly loaded failing module cites RF-4+.
- **§14.5:**
  - the heading is `[Tested]`;
  - item 2 adds the parse and read leg;
  - each session-lock bullet and the release paragraph cite the SL, RF, UR-1
    and SQ cells and the admission rows.
- **§15.1:**
  - the lock sentence adds SL-1, SL-8 and the unreadable-bytes cells;
  - item 2 cites IS-1, FS-1 and the chokepoint row;
  - the never-recorded file is `[S122]` RED-allocated (ACT-1047).
- **§15.2.3** is `[Tested+Neg]`.
- **§14.6** was already `[Tested]`. No cleared row remains unrestored.

### Review N3 — a never-recorded backing file (2026-10-02)

**Basis.** Review N3 (required) with `.local/review-s122-lock/probe9.py`. <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
QA ran `.local/qa-s122-6b-final/n3_probe.py` against a copy of <!-- doc-check: literal reason="Session-local log named as provenance; not retained" -->
`target/debug/cranelisp` (sha256 `e332dc6b…`, built 2026-10-02 08:51:57 from <!-- doc-check: literal reason="Build output path named on purpose" -->
the final W4 sources), with no stdlib. The output is in `n3_observed.txt`
there. QA ran no Cargo.

| Case | Differs from the subject in | Observed |
|---|---|---|
| `subject-absent-then-created` | — (no `user.cl` at start; `(defn k [] 9)` written after the first prompt; then `(defn h [] 2)`, `(k)`) | No notification and no warning. `(k)` is an undefined variable. The final file is `(defn h [] 2)\n` |
| `absent-then-created-expr-first` | `(k)` before the definition | `(k)` is undefined; the file is overwritten as above |
| `sibling-present-at-start` | `user.cl` is `(defn g [] 1)` at start | `[updated: user.cl]`; `(k)` gives 9; the file holds `k` and `h` |
| `sibling-created-by-session` | `(defn g [] 1)` entered first, so the session writes the file | as above |

- **Classification.** Defect, required: silent loss of user-authored source.
  Filed as
  ACT-1047, closed S123,
  class `lost-update`. It predates S122.
- **Mechanism: confirmed by sibling and source.** The siblings differ only in
  whether a record exists. `backing_file_changed_unseen` returns `false`
  with no record. The seam was read in source, not observed.
- **Requirement: open.** Whether the created file is loaded or only protected
  is the user's decision, through `spec`. The allocated RED (FC-1) asserts only
  the leg both answers share: the user's bytes survive.
- **Not new intake.** In both siblings regeneration writes `h` before the
  reloaded `k`. That is §15.4 rule 2, the accepted nonconformance carried
  with ACT-1005.

### Judgment: Phase 6b is adequately evidenced, with the residuals below

The Phase-6b corrections are each evidenced RED, then GREEN, or by recorded
output where noted. Each correction passes in one full suite on the final
tree, and review found nothing further in their scope. The corrections are
ACT-1037, the session lock with ACT-1044, the `/quit` and EOF status,
ACT-1019 with R1–R3, PF-1, review findings 1–3, ACT-1045 and ACT-1046. Every
RED in that suite traces to an open filing.

**Evidence classes.**

- **Acceptance:**
  - the SL, SQ, RF, RS, UR-1, LK-1, IS and FS cells, and the ACT-1019 cells;
  - the ACT-1037 cells;
  - the module rows named on each band.
- **Safety fences:**
  - the watch-hang cell and RB-5;
  - the §14.8 cells;
  - the cycle-exception cells;
  - the defect guards that stay RED.
- **Diagnostic observers:** the REPL discovery replay and the 13 showcase
  demos.
- **Maintenance checks:**
  - the document checker and both spec verifiers;
  - public-API baselines;
  - the golden-CLIF lanes;
  - the three wall-clock witnesses (`lenient_vec_map_reduce_parallelizes`
    and the two concurrency cells).

**Residuals.**

- **Open defect guards (25 REDs).** These are carried, not accepted:
  - ACT-1040, ACT-1041 and ACT-1042: panic propagation, which is
    memory-unsafe (ACT-1040);
  - ACT-1030: an observed use-after-free;
  - ACT-1034, ACT-1035 and ACT-1036;
  - ACT-1038 and ACT-1039;
  - ACT-0985 §5.13.1;
  - ACT-1026 D1-M/D1-L, ACT-1018 and ACT-0976: leaks.

  Whole-compiler memory safety is not accepted (SPRINT, Phase-5 checkpoint).
- **New:** ACT-1047 (N3), RED-allocated and awaiting the user's ruling.
- **Carried to S123** (SPRINT, Phase-5 checkpoint and Phase-6b approval):
  0934, 0694 Class I with ACT-1025, ACT-1022, ACT-1020, ACT-1031 with its
  leads, ACT-1032, and the audit's R1–R12.
- **Unallocated cells:**
  - a save during an evaluation (§14.2);
  - an omitted export (§14.2);
  - deleting a loaded file, which awaits the user;
  - permission denied (§0.5.5 rule 4);
  - the lenient-cache lead.
- **Open instrument debt:**
  - the two concurrency witnesses are unrepaired;
  - QA has seen no record of the eight isolated
    `lenient_vec_map_reduce_parallelizes` runs.

**Release recommendation.** Phase 6b's corrections may be accepted. The 25
guards and ACT-1047 are carried as open defects. They are not grounds to hold
the Phase-6b artifacts, and the compiler is not memory-safe while ACT-1040 and
ACT-1030 stand.
