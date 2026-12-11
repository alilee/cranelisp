# Backend — context design

> **Owner**: `design`, narrow-deployed to `cranelisp-backend`.
>
> **What this document is**: the backend's interior — how the crate is shaped,
> what it must not do, what is measured and what is merely asserted, and the
> index to the subordinate designs. It is the entry point for backend design
> work.
>
> **What it is not**: it does not restate the boundary or the public surface.
> `design/arch/bounded-contexts.md` §3 owns the bounded context, what crosses it
> and the invariants the crate upholds; the per-item `///` rustdoc in
> `crates/cranelisp-backend/src/` owns the exact Rust obligations and
> `public-api.txt` is their evidence. Where any statement here disagrees with
> those, they win. Code conventions, the submodule seam map and the debug hooks
> are `dev`'s, in `crates/cranelisp-backend/AGENTS.md`.

## 1. What the crate is

Typed AST in, executable code out. The backend translates symbol-table entries
into Cranelift IR and produces artefacts: in-memory code for direct execution,
object files for linking, and the cache pair for re-use across sessions.

Three properties shape everything else:

- **One emission path.** `compile_to_module` is the only place CLIF is emitted.
  Mode is a property of the `Module` the caller supplies, never a parameter, and
  the emitted CLIF is identical either way (`jit-object-convergence.md` §1).
- **No cadence, no locks.** Compilations run concurrently over disjoint inputs.
  See [Concurrency](#4-concurrency) for the crate-local locking rule.
- **It decides nothing it could be told.** Name resolution, type identity,
  ownership modes and concreteness all arrive as resolved values. The reading
  discipline is defined below.

Out of scope: inference (typecheck), expansion (frontend), scheduling (int),
runtime helpers (intrinsics/primitives — the backend declares them as imports).

## 2. The reading discipline — a pure keyed consumer

This is the crate's defining property and the single largest simplification in
its history. Every semantic identity the backend consumes — call target,
constructor, effect, extern, arity, ownership summary, type identity for
layout, tags, drop glue and schema — arrives from typecheck as a resolved,
fully-qualified value. The backend performs **one direct keyed fetch** on it and
discriminates on the fetched entry's kind. The projections are on
`CompileContext` (`compiler/context.rs`).

**There is no resolver.** No precedence walk, no import-chain re-follow, no
global scan. The former resolver family and its arbitrary-order fallback scan
were deleted; `resolution.rs` retains only fixed name-*composition* schemes.
The standing gate is structural: zero resolver entry points under `compiler/`.

**A miss is loud.** A carrier miss, an entry miss or a slot-less template at a
value read is a hard, located codegen error — never a fallback, never a
re-resolution. The `Option`-and-fallback convention was replaced by exhaustive
matches on the closed carrier sums, which makes "unresolved" unconstructable at
this boundary rather than merely rejected. A direct call matches the fetched
entry's life exhaustively and never looks a function up by its written name
([compile-to-module](compile-to-module.md) §19; designed S127, not yet built).

**Why it is structural, not stylistic.** A second resolver has to agree with
typecheck's, and repeatedly did not — the recurring "two resolvers, one name"
class, including run-to-run wrong-tag nondeterminism. Identity that the backend
re-derives is identity that can disagree. The same rule governs smaller
judgments: self-call identity is ONE shared predicate (`is_self_call`) consumed
by the TCO back-edge decision and the spark classifier, so they can never
diverge; before it existed each judged
identity by bare written-name equality and a shadowed call looped forever.

**Where a judgment is genuinely the backend's, it stays here.** The scope-stack
slot behind a local binder is backend-owned — the carrier ships binder
*identity*, not a slot. A binder absent from the scope stack is a producer
contract breach and fails hard with the binder named, not a soft codegen error.

**Keyed type and constructor reads fail in every profile** (user ruling,
2026-11-15). `constructor_metas` and
`ctor_field_types` (`compiler/context.rs`) return a keying-drift codegen error
when the module table, a constructor's canonical and bare probes, or the
pattern constructor's entry misses. Neither degrades to an empty result, and
neither relies on a debug assertion. Grade: measured, by one unit cell per arm
with a resolving control (`compiler/context/keyed_read_hardening_tests.rs`).
This supersedes the release-build skip that
`design/arch/dotted-ctor-canonical-keys.md` §10.5 accepted.

- **Field types are read at the instantiation.** `ctor_field_types` delegates
  to `cranelisp_types::ctor_field_types_at` and yields `ConcreteType`s. A
  parametric constructor reached without type arguments is a `ParamArity`
  keying error, a residual instantiation and a short declaration are located
  refusals ([release contract](non-concrete-release-contract.md) §7.4 step 1),
  and each refusal is measured by `compiler/context/ctor_field_channel_tests.rs`.
- **One keyed reader stays release-silent: the platform schema walk.** Its
  public entries, `compute_layout_hash` and `generate_schema`, return a
  `String`, so a miss is skipped under a debug assertion. The consequence is
  a wrong layout hash, which the platform load refuses
  ([trace codegen](trace-codegen.md) §3).

## 3. Internal shape

The kept-current module and seam map is `crates/cranelisp-backend/AGENTS.md`;
this document does not carry a second inventory, because the ones it used to
carry decayed through three reorganisations before anyone noticed.

**The maintainability problem is the ownership stratum.** The helper
duplication families of the S75-era audit (the arity-cloned extern-call ladder,
the cloned COW skeletons, the twin symbol-table walkers) are single
parameterised helpers. `compiler/fn_compiler.rs` and `compiler/apply.rs`
remain the crate's largest files, and `FnCompiler` carries many fields of
ownership state. The S122 audit ([`audits/cranelisp-backend-s122.md`](https://github.com/alilee/cranelisp/blob/66561a42/audits/cranelisp-backend-s122.md) F4, at 66561a42)
judged that file size is not the issue; the many separate answers to "who owns
this reference" were. [Uniform counting](uniform-counting.md) §5 deleted those
deciders at the S123 W2 cutover, and §0 of
[ownership codegen](ownership-codegen.md) schedules the remaining placement
mechanisms out. Whether `FnCompiler`'s remaining field count warrants `arch`'s
attention is to be re-measured after the S124 retirements, not before.

**Drop-glue builders stay separate.** ADT glue
(`DropGlueRegistry`), the two capture-envelope glues (one shared envelope,
`emit_capture_dec_glue`) and Vec release (`emit_vec_rc_dec_with_drop` over
the Vec drop entries, scalar or counted after row B18) keep their own builders. What must agree among them is
already single-sourced: glue identity, the nullary guard, field discharge only
on the last reference, and release by type through `emit_typed_rc_dec`. What
differs is real: capture glue builds in its own context before the enclosing
builder can reach the registry, and Vec release is a runtime teardown behind
an rc gate. A shared skeleton would carry a mode for each.

**Cost of the condition.** Review cost in these files is dominated by
re-establishing the invariants of the surrounding thousands of lines, not by
understanding the change. That is the whole of Principle 6's complexity budget
argument, and it is what makes feature work here slow.

## 4. Concurrency

The backend reads shared state and writes through narrow, interior-mutable
seams. It takes **no lock of its own**.

- Symbol tables are read through a concurrent map; reads are shard-scoped and no
  exclusive borrow is ever required.
- The Cranelift module is exclusively borrowed for the duration of one
  `compile_to_module` call and never shared across threads.
- Slot *layout* is pinned before codegen; workers fill slot *contents* in any
  order, in parallel, with no inter-worker coordination.
- Publishing a compiled symbol's lifecycle owner goes through the types-owned
  publication capability, briefly and per entry.

The reclaim safety invariant — no derived function pointer is reachable once a
JIT's retention root hits zero — is **upheld externally**, by int's atomic
GOT-swap discipline and by the named retention owner every published pointer has
(Principle 22; `design/arch/bounded-contexts.md` §3 invariant 5, with the
session-lifetime pool in `design/int/session-transaction.md` §6–§7). A closure's
embedded `code_ptr` and `drop_glue_ptr` follow the
[intrinsics closure-layout contract](../arch/bounded-contexts.md) and are raw addresses
into their creating compilation's pages; it is the owner's retention, not GOT
routing, that keeps them valid. The backend relies on that; it does not enforce
it, and the asymmetry is deliberate.

There is nothing to flag here, and that is an outcome rather than an omission:
the crate introduces no shared mutable state for a review to worry about.

## 5. Observability

The target is that when a miscompile fires, the signal needed to find it is
already visible — CLIF, RC traffic, last-use decisions, GOT-slot population.

- **CLIF** — a stderr dump filtered by module or module-and-symbol during
  compilation, plus on-demand capture for the REPL. The capture flag is a
  parameter the caller sets only when introspection is live, so batch runs skip
  the rendering rather than producing it and dropping it unread. The stderr dump
  is independent of that flag. The capture is per function: each compiled
  target gets its own CLIF, code size and JIT address, and nothing is joined
  ([compile-to-module](compile-to-module.md) §8). Cache-hit paths do not
  re-codegen, so restored code has no CLIF; how the binary answers for it is
  int's ([int §4.3.2](../int/int.md#432-reading-an-owners-code)).
- **Disassembly is never stored.** It is re-derived on demand, because it costs
  far more than CLIF capture and is asked for rarely. The read happens only
  while the target's live GOT slot holds the address its artefact recorded
  ([compile-to-module](compile-to-module.md) §11).
- **RC** — tracing of inc/dec events and a live-allocation check that catches
  double frees; per-site tallies behind their own gate.
- **GOT-slot population has a first-class observer.** The backend owns only the
  observer *contract* and emits on its two write sites; with nothing registered
  the emit path is a single relaxed null check. The buffer, activation,
  formatter and redefinition tags are int's. This was chosen over extending the
  introspection artefact, paralleling the IO observer.

**Per-member failure attribution.** A failing batch member's error names that
member, attached at the body loop where the identity is in hand, and cannot
publish to the live GOT ([compile-to-module](compile-to-module.md) §15).

**Every codegen gate is byte-identical when off.** That phrase in a gate's
rustdoc is a contract, not a comment: it is what lets a gate ship dark and what
makes a golden-CLIF diff meaningful. The corollary is the acceptance rule for
any pure extraction or refactor — **a non-empty golden diff means the extraction
was not behaviour-preserving; the refactor is wrong, not the golden.**

## 6. Cache and linking

`module-caching.md` and `compile-to-module.md` carry the mechanism; the
interior facts worth stating once here:

- **Writes.** The backend owns the persisted format and writes two of its
  files: `write_meta` writes a module's sidecar and `write_manifest` writes the
  index, each through a temporary file and rename. The object is the ordinary
  emission entry against an object module, finalised **by the caller**; int
  emits its bytes and writes the `.o` itself. There is no separate
  object-compile entry, which keeps mode out of the entry point. Int decides
  when to write and where the cache directory is
  ([module caching](module-caching.md) §7).
- **Reads.** The cache-hit path is not a parallel codepath. It lives inside the
  ordinary recursive module registration. Symbol resolution returns a typed
  result, never an option: **a resolution failure is a cache-load error, never a
  silently skipped slot.** That shape exists because the option-and-skip pattern
  silently pushed NULL slots and shipped.
- **Schema versioning.** The persisted sidecar carries a schema version; a
  mismatch invalidates the cache as if dependencies had changed, rather than
  surfacing a deserialisation error. Read the current value from the constant —
  a literal in prose goes stale, and did.
- **One object, two readers.** The same `.o` is consumed by the in-process
  linker on a JIT cache-hit and by the system linker under `--link`. The backend
  emits identical CLIF for both; only the resolver at finalize differs. The
  `--link` entry-point alias is int's job, not the backend's.
- **Emission is a function of the inputs; object bytes are not promised.**
  - *Required.* Each function's CLIF is a function of the entry's inputs:
    the targets, the symbol tables, the covered trace modules and the
    flags. JIT/object convergence (§1.1 of
    [that design](jit-object-convergence.md)) and the golden-CLIF oracle
    (§5) both rest on it, because the JIT and the object pass are separate
    compilations of one module. An emission order taken from hash-map
    iteration breaks it. The one known site, the trace form's
    within-module order, is corrected (`e8a9cac5`;
    [trace codegen](trace-codegen.md) §1.3).
  - *Not required.* The object file as a whole: section, symbol and data
    order. Nothing reads object bytes as an identity. The cache keys on
    sources and the build identity ([module caching](module-caching.md)
    §3), and both linkers resolve by symbol name. `qa` observed differing
    `.o` bytes across cold builds of a module with no trace form; that is
    within this rule. *Asserted; falsifier:* two cold builds of one module
    whose per-function CLIF dumps (`CRANELISP_CODEGEN_DUMP=*`) differ.
  - *Trigger for more.* A requirement for reproducible build output, for
    example release provenance in Phase H, is a new obligation from the
    user through `spec`. It would extend the rule to the whole object.
- **The in-process linker exists** because a JIT-mode cache hit cannot use the
  system linker: it must map an object and resolve relocations against
  in-memory addresses.

## 7. Runtime failure

**Emitted code raises nothing and calls nothing that ends the process.** Every
primitive reports failure through its type, runtime panics are not a language
category, and a defect may end the process on its signal
([spec §12.7](../../spec/12-runtime.md#127-error-model), §12.7.2.1, §12.7.3,
§12.7.8; user rulings S125-Q12, S126-Q1, S126-Q2 and S126-Q5). The backend's
share is rows [RP-1](../arch/interfaces.md#robust-primitive-schemes-row-rp-1)
and [PN-1](../arch/interfaces.md#the-panic-entry-removed-row-pn-1).

**Status.** Rows RP-1 (§7.1–§7.2) and PN-1 (§7.4–§7.6) are both in the
uncommitted S126 Phase 5 working tree (read 2026-12-02). Division goes
through its slot, the Vec forms return their failure value, the match
fallthrough is a bare trap, and the operator spelling map and the `raise`
module are gone. Intrinsics no longer exports `runtime/panic`. §7.8 holds the
evidence and the one module row still owed.

| § | Topic |
|---|---|
| 7.1 | Division: one realisation, through its slot |
| 7.2 | The robust Vec forms |
| 7.3 | A uniquely held vector's update loop stays linear — the measurement |
| 7.4 | The match fallthrough is a trap |
| 7.5 | The operator spelling map goes |
| 7.6 | What leaves the crate |
| 7.7 | Arithmetic emitted inline |
| 7.8 | Build order, cache and evidence |
| 7.9 | Stack probes |

### 7.1 Division: one realisation, through its slot

- **`div-i64` is never lowered inline.** It is in neither name list of
  `primitives_inline` (the dispatch match and `is_known_builtin`), and the
  backend emits no checked divide (S126-Q2). Every site reaches primitives'
  extern body through the GOT like any other extern row: a direct call, a
  value use and a partial application
  ([primitives design](../primitives/primitives.md) §2.5; RP-1 condition 1).
- **The backend knows nothing about division's result.** The body builds the
  `Option Int` value, so the backend neither names `Option` nor tests the
  divisor. A call costs more than an inline `sdiv`; that is a constant factor,
  which the dev tier does not keep
  ([Principle 27](../arch/principles/27-dev-tier-optimises-only-against-blow-up.md)).
- **An inline shortcut never changes a row's result representation.** The
  shortcut may stand in only for an extern row whose scheme's result is `Int`,
  `Float` or `Bool`, because its emission returns a bare word. *Measured* by a
  module census that compares the shortcut's name set with the schemes in
  `PRIMITIVES_TABLE`; its detection proof plants `div-i64` back in the set.
- **Trace trees change.** An extern row holds a slot, so a traced program now
  records a `primitives/div-i64` frame for each division
  ([spec §4.12.3](../../spec/04-expressions.md#4123-what-is-traced): inline
  primitives are invisible; extern primitives are recorded). `qa` re-reads any
  trace cell that divides.

### 7.2 The robust Vec forms

`vec-get` and `vec-set` stay inline, because a polymorphic operation has no
slot. Spec §12.7.2.1 fixes their results; primitives' declaration rows fix the
schemes and ownership facts (primitives §2.5, §3.2).

**The result's constructors are read from the declaration (RP-1 condition 2;
[Principle 24](../arch/principles/24-resolve-once.md)).**

- Each site already holds the primitive's key in `primitives`. One keyed fetch
  of that row gives its scheme; the scheme's result type names the sum; the
  sum's constructors come from `constructor_metas`, as for any ADT.
- The sum must have exactly two constructors: one bare tag, which is failure,
  and one with a single field, which is success. Tags come from the
  constructors' metadata. Any other shape is a located keying error at the
  call. No constant and no constructor name is spelled in the backend.
- This single-sources the result type with the declaration
  (the S126 architecture review's risk 2, a primitive's type written in three
  places):
  the backend does not restate it, so a declaration and a lowering that
  disagree fail compilation at the call rather than reading a heap pointer as
  an element.

**`vec-get`.** The index guard compares the index with the length.

- In range: load the element, duplicate it by its category, and construct the
  success node with the element as its one field. The node owns its own
  reference, so its lifetime is independent of the vector's.
- Out of range: the failure tag.
- Both arms join, and the vector is released after the join, after the
  duplicate.

**`vec-set`.** The index guard compares the index with the length.

- In range: the copy-on-write core is unchanged. The `rc == 1` probe chooses
  in place or the copy entry, which then releases the source. The updated
  vector is moved into a new success node.
- Out of range: release the vector through its rc-checked teardown, release
  the new element through the element type's canonical release (the adapter
  the in-place arm already uses for the overwritten element), and yield the
  failure tag. Failure does not return the original vector (§12.7.2.1).
- The copy entries are reached only in range, which is their stated
  precondition ([intrinsics ownership §2](../intrinsics/ownership-and-disposal.md#2-the-typed-handle-vocabulary)).
  Which copy entry is chosen is [compile-to-module](compile-to-module.md) §18.3.

**One core per operation.** The static site, the value-position wrapper and
the partial-application wrapper all reach the same builder-parameterised core,
whose guard's out-of-range target is the failure arm. Construction goes
through the one ADT construction helper used by generated wrapper bodies.

**The declarations stay true.** Emission reads no summary
([ownership codegen](ownership-codegen.md); safety register R1). What this
lowering does is what makes primitives' rows true: `vec-get` consumes its
vector and returns a fresh node or the canonical tag; `vec-set` moves its
vector and its element into the result in place, and consumes both on the
copy and failure arms.

**Cost.** Every successful `vec-get` and `vec-set` allocates a node
(architecture review risk 4). That is a constant factor.

### 7.3 A uniquely held vector's update loop stays linear — the measurement

**The claim.** Under [uniform counting](uniform-counting.md) §4, the loop

```clojure
(match (vec-set v i x)
  [(Some w) (fill w (+ i 1) n)]
  [None (empty)])
```

keeps `w` uniquely held. `vec-set` is `v`'s last use, so `v` moves in at count
1 and takes the in-place arm, and the vector moves into the success node. At
arm entry the match duplicates `w` (count 2) and drops the scrutinee; the
node's glue releases its field (count 1) before the body runs. The next
`vec-set` again takes the in-place arm.

- `design`(primitives) offered another reading: `w` is a borrowed field of a
  node kept alive to its last use, so the count is 2 at the next update. The
  counting rule has no borrowed binder (uniform counting §1, reading U′), so
  the design predicts otherwise. Root `AGENTS.md` §Assurance makes the claim
  unbinding until it is measured.
- **A failure arm that names the original vector is quadratic.** `[None v]`
  extends `v`'s last use past `vec-set`, so `v` is duplicated before the call
  and every update copies. That follows from §12.7.2.1 (failure does not
  return the original vector) and is a point for `docs` and `training`.

**The measurement runs on today's source.** The robust form's ownership path
is emulated at the site by wrapping the current `vec-set`'s result in the
success constructor: `(match (Some (vec-set v i x)) …)`. The vector moves into
a fresh node and the match takes it apart exactly as the built form will.

| Program | Shape | Purpose |
|---|---|---|
| M0 | `(fill (vec-set v i i) (+ i 1) n)`, a tail self-call | control: today's linear loop |
| M1 | `(match (Some (vec-set v i i)) [(Some w) (fill w (+ i 1) n)] [None <a fresh empty vector>])` | subject |
| M2 | M1 with the failure arm `[None v]` | detection proof: the observable sees a copying loop |

Each builds its vector of length `n` with a `vec-push` loop first, then fills
every index once, and its `main` prints the vector's length. Write them with
qualified `primitives` names, with no dependency on the standard library.

- **Observable.** With `CRANELISP_RC_STATS=1` under `--run`, the
  `[RC_STATS]` line's `reuse_hit` and `reuse_miss`, at `n = 10000`. The build
  loop's `vec-push` adds hits only.
- **Threshold.** M0 and M1 each report `reuse_miss=0`; M2 reports
  `reuse_miss` of at least `n`. Then, with statistics off and one run each,
  M1's wall time at `n = 100000` is under 30 times its time at `n = 10000`
  (linear is about 10, quadratic about 100).
- **Pass:** the ruling holds and §7.2 is built as designed; `qa` re-runs M1 on
  the built form as a cell. **Fail** (M1 misses): the shape returns to `arch`
  and the user with N2, as architecture review §5 risk 1 states.
- **Requested from `sprint`**, for the single agent that runs tests.

### 7.4 The match fallthrough is a trap

- **Compile-time exhaustiveness stands; no runtime safety net is required**
  ([spec §6.5.3](../../spec/06-pattern-matching.md#653-runtime-safety-net);
  S126-Q5).
- **The block reached when every arm's test fails ends in a trap
  instruction**, with no call and no message. A match with no arms jumps to
  it.
- **Zero cost.** The block exists because the last arm's test branches to it;
  a path that matches executes nothing more than today.
- **Why a trap rather than eliding the last test.** Reaching the block means a
  defect, such as a tag outside the type from a host-built value or keying
  drift. A trap ends the process on its signal (§12.7.8). An elided test would
  read the fields of the wrong constructor. Eliding saves one comparison per
  match, a constant factor.
- The trap carries its own user trap code, `user1`
  (`compiler/match_codegen.rs`, `MATCH_FALLTHROUGH`), so a CLIF dump names
  the block. The block owes no release, because the trap ends the process.
  Intrinsics' handler forwards the signal to its recorded action, as it does
  any trap that is not stack exhaustion
  ([process lifecycle §1.8](../intrinsics/process-lifecycle.md#18-the-trap-guard-one-disposition-armed-per-thread)).
- *Measured* by `compiler/match_codegen/fallthrough_trap_tests.rs`: the
  fallthrough block is one trap and the match emits no call and places no
  message; a match with no arms jumps from its scrutinee's block to the trap.

### 7.5 The operator spelling map goes

**Rule.** An operator spelling in value position is an ordinary name. A
typecheck-resolved trait method takes `compile_var`'s `resolved_call` arm
(`compiler/literals.rs`); any other operator spelling, such as a user's
`(defn / …)`, takes the keyed function-as-value path like every other name.
No spelling-to-primitive map and no operator wrapper path exist.

- **Why there is no map.** The map that stood here bound `+`, `/`, `=` and
  seven more spellings to `Int` primitives (architecture review §5 risk 3).
  It was reachable only by a global whose own name is an operator spelling,
  and it then bound the primitive in place of the user's function: a second
  resolution by spelling
  ([Principle 24](../arch/principles/24-resolve-once.md)). After RP-1 a
  bound `div-i64` would also return `(Option Int)` where its type says
  otherwise. Every row had the same fault, so the whole map went.
- **A program that relied on the map** fails at `compile_var`'s terminal arm
  with a located error. That is a request to `arch`: typecheck would have to
  publish more, not the backend resolve by spelling.
- *Measured* by `compiler/literals/operator_spelling_tests.rs`: a global
  function named `/`, and one named `+`, used as a value, each call their
  own body.
- No public item changed.

### 7.6 Nothing emitted ends the process by a call

- The crate has no raise path: no panic handle, panic message source or
  handle field on the compile context. Intrinsics' catalog has no
  `runtime/panic` row, and the declaration loop declares only catalog rows
  (`jit.rs::declare_intrinsics_generic`), so no compile can declare the
  entry through the loop.
- Nothing emitted calls intrinsics' terminator. A defect that emitted code
  detects is a trap (§7.4), and a faulting operation is a failure value
  (§7.1–§7.2, §7.7).
- Safety register R13 states the emitted half
  ([R13](../arch/safety-invariants.md#4-the-foundational-invariant-register);
  `arch`'s): emitted code names no entry that ends the process.
- *Residual.* A site that declares a name itself, outside the loop, is not
  stopped by construction. §7.8's owed module row measures it.

### 7.7 Arithmetic emitted inline

Spec §12.7.3: an operation behaves as Cranelift defines it unless it would
fault, and a faulting case is reported through the result type.

- `add-i64`, `sub-i64` and `mul-i64` wrap: `iadd`, `isub`, `imul`, unguarded.
- Shifts take Cranelift's semantics, the amount modulo 64, which the existing
  `shift_count_mod_64` row pins.
- Float division follows IEEE 754 and does not fault.
- After §7.1 no inline integer operation can fault: `sdiv` and `srem` are not
  emitted. A future primitive whose operation can fault is an extern row with
  an `Option` result, or an inline form that reads its result's constructors
  as §7.2 does.

### 7.8 Build order, cache and evidence

**Order.** Built in the order of architecture review §7: row B18's Vec
entries, then RP-1 (division, `vec-get`, then `vec-set` after §7.3 passed),
then the backend's PN-1 step with its own `CACHE_SCHEMA_VERSION` bump, then
intrinsics' removal of the export. All are in the uncommitted working tree.

**Module rows `dev` writes, each seen to fail first.**

- Division: the CLIF of a static `div-i64` call is a slot call with no `sdiv`;
  in the JIT, `Int.MIN / -1` and a zero divisor give the failure value and an
  ordinary quotient gives success; the inline census of §7.1 with its planted
  detection proof.
- `vec-get`: out of range gives the failure tag with allocations balanced; in
  range gives a success node whose element survives the vector's release; a
  fixture declaration whose result is not a two-constructor sum is a keying
  error at the call.
- `vec-set`: out of range releases both owned arguments, with a counted
  element, and balances; in range at count 1 takes the in-place arm
  (`reuse_hit`); at count 2 it copies and the original is unchanged.
- Match: the fallthrough block is a trap with no call (§7.4, in source).
- §7.5's row (in source).
- **Owed:** no compile declares `runtime/panic`. Compile, through the
  production entry and in both module modes, a body that reaches every
  former raise site: a match, a static `div-i64` call, and a `vec-get` and a
  `vec-set` with their guards. Then read every function declaration in the
  finished module and assert that none is named `runtime/panic`.
  *Detection proof:* declare `runtime/panic` as an import in the same module
  before the read, and the assertion fails naming it.

The end-to-end cells are `qa`'s
([S126 evidence delta](../../tests/plan/s126-evidence-delta.md)).

**Frame size, for the record.** After row B18 the backend allocates no
explicit stack slot; the trace wrapper's parameter array was the only one.
A frame is spill area, which grows with the values live across a call (for
example a vector literal's elements, live across `runtime/vec_new`), so it is
not bounded by construction. Exhaustion recognition does not depend on a
bound (row SD-1; `arch`, 2026-12-01). Because the frame is unbounded, §7.9
probes it.

### 7.9 Stack probes

**Rule.** No emitted frame can move the stack pointer past a thread's guard
region without touching it. A frame that would reach past the guard faults
on the guard instead of writing beyond it. This is a memory-safety control
(user ruling, 2026-12-01, "yes"; [interfaces row SP-1](../arch/interfaces.md#stack-probes-in-emitted-code-row-sp-1);
safety register row R23, [§4](../arch/safety-invariants.md#4-the-foundational-invariant-register)).
It is separate from the exhaustion diagnostic: row SD-1 neither needs nor
reads it.

**Status: in source, uncommitted (S126 Phase 5 Wave 1, 2026-12-01).**
`cache/object.rs::build_isa` sets the three flags below, and
`cache/object/stack_probe_tests.rs` carries the module rows and the planted
detection proof. The flags are named explicitly because Cranelift 0.116.1
(the `Cargo.lock` pin) defaults `enable_probestack` to false.

**Settings.** `build_isa` sets three flags, each named explicitly so that a
change of Cranelift default cannot move them:

| Flag | Value | Why |
|---|---|---|
| `enable_probestack` | `true` | Turns probing on. |
| `probestack_strategy` | `inline` | The only strategy both supported targets admit. |
| `probestack_size_log2` | `12` (4 KiB) | Must not exceed the smallest guard region of any thread that runs language code. |

- **Why inline.** Under `outline`, aarch64's `gen_probestack` is
  `unimplemented!`, so the compiler would panic on the first frame of 4 KiB
  or more. On x86-64, `outline` calls Cranelift's `Probestack` libcall, which
  neither the JIT's symbol map nor the linked executable provides. Supplying
  it would add a runtime symbol and a call to every large frame. Inline
  probing needs no symbol and no call.
- **Why 4 KiB.** A probe interval no larger than the guard region guarantees
  that the guard is touched. The smallest guard in use is one page on a
  4 KiB-page host: glibc's default thread guard, which Rust's `std` threads
  inherit. Hosts with larger pages, such as 16 KiB on macOS arm64, have
  larger guards, so 4 KiB is safe on every supported host. A larger interval
  would cut probes only on those hosts, at the cost of a host-dependent
  setting. One value keeps emission the same across hosts.

**Guard assumed per target.** The probe interval is 4 KiB on every target.
"At least" is the assumption; the sources are the host's defaults, not
verified per thread.

| Target | Page | Main-thread guard | Spawned-thread guard assumed |
|---|---|---|---|
| x86-64 Linux | 4 KiB | the kernel's stack guard gap, far above 4 KiB | at least one page, 4 KiB (glibc default, inherited by `std` threads) |
| aarch64 Linux | 4, 16 or 64 KiB | as above | at least one page, 4 KiB or more |
| aarch64 macOS | 16 KiB | at least one page | at least one page, 16 KiB |

The unprobed case needs the same assumption. A frame under 4 KiB leaves an
untouched span under 4 KiB between its top store and the next call's store,
so it is safe while every guard is at least 4 KiB. The guard of a spawned
thread that runs language code is not verified. It is the first falsifier
under Grade below.
- **One construction point.** Every ISA in the crate comes from `build_isa`,
  and no other crate or the binary builds one (read 2026-12-01). The JIT and
  the object pass therefore probe identically. Probes are machine code
  emitted after register allocation, so the CLIF is unchanged: JIT/object
  convergence, CLIF dumps and the golden-CLIF oracle are unaffected
  ([JIT/object convergence](jit-object-convergence.md) §1).

**What Cranelift emits** (0.116.1, `machinst/abi.rs` prologue; per-target
`gen_inline_probestack`). The emitted probe size counts spill area, clobber
saves and outgoing arguments, plus the setup area of a non-leaf function.

| Frame | x86-64 | aarch64 |
|---|---|---|
| Under 4 KiB | No probe; machine code unchanged | No probe; machine code unchanged |
| 4 KiB up to the unroll limit | Up to four pairs, each lowering `rsp` by 4 KiB and storing at it, then one `rsp` restore | Up to three pairs, each lowering `sp` by 4 KiB and storing at it, then one `sp` restore |
| Above the unroll limit | A loop of the same pairs, five instructions | A loop that stores at `sp` minus a falling offset while `sp` stays put |

The S126 ruling records the first row: frames under a page carry no probe.
Without a probe the untouched span between one frame's top store and the
next call's store is under 4 KiB on both targets. So no 4 KiB guard can lie
entirely inside it.

**Cost on execution that does not fail.**

- Frames under 4 KiB, which by the §7.8 reading are nearly all emitted
  frames, run identical machine code. Their cost is zero.
- A frame of *n* KiB, *n* ≥ 4, executes about *n*/4 stores and stack-pointer
  adjustments per call: one store per 4 KiB, each to a page the frame
  occupies anyway.
- Compile time and code size grow only for those frames, by at most one
  probe sequence each.
- The bound is structural: it follows from the probe-count rule above, and
  no benchmark gates it.

**Cache.** One `CACHE_SCHEMA_VERSION` bump in this change-set
([module caching](module-caching.md) §14.2, a safety property of every
frame). Without a bump, an unprobed cached object could restore under the
empty-fingerprint residual of [module caching](module-caching.md) §12.

**Sequencing.** This is its own change-set. It carries, together, the
setting in `build_isa`, the bump, R23's detection proof (the module rows
below), and the bounded-contexts §3 invariant, whose text `arch` applies.
None of these lands without the others. It has no code dependency on the
B18 cascade, RP-1 or PN-1 (§9), and every evidence run after it, including
row SD-1's T-STACK cells, measures the shipping frame shape. Its bump is its
own unless the change-set lands together with another backend change-set
(§9, Cache).

**Module rows `dev` writes.** The positive rows are seen to fail against the
current `build_isa` first:

- `build_isa(false)` and `build_isa(true)` each report `enable_probestack`
  true, `probestack_strategy` inline and `probestack_size_log2` 12.
- Compile three functions through `build_isa`, with explicit stack slots of
  about 2 KiB, 8 KiB and 64 KiB, and read their machine code through the
  crate's host disassembler, the one `produce_disasm` uses. Run this under
  both modes' ISA settings (`is_pic` false for the JIT, true for objects):
  - 8 KiB shows the unrolled probe and 64 KiB shows the probe loop.
  - 2 KiB is byte-identical to the same function compiled with probing off.
    This is the negative leg: frames under a page pay nothing.
- *Detection proof.* With `enable_probestack` planted false, the 8 KiB and
  64 KiB assertions fail and the 2 KiB assertion holds. This is R23's unit
  form of the proof; it moves R23 off `asserted-but-unproven`.

**Grade.**

- *Structural.* Each emitted frame is probed through the one ISA
  construction point.
- *Measured.* The module rows above, with their detection proof.
- *Asserted, with named falsifiers.*
  - Every thread that runs language code has a guard of at least 4 KiB.
    *Falsifier:* such a thread created with a smaller guard or none, for
    example a thread builder that sets the guard size, in the binary or in
    the linked runtime.
  - Cranelift's inline sequence leaves no untouched span of 4 KiB or more.
    *Falsifier:* a disassembled frame just above a multiple of 4 KiB whose
    touches are 4 KiB or more apart.
- *Outside this design.* Rust-compiled frames, including primitives,
  intrinsics and the host, carry rustc's own probes.

**For row SD-1.** Every probe on x86-64, and every unrolled probe on
aarch64, stores at the lowered stack pointer, so a probe fault lies at the
interrupted stack pointer. That falls within any window. The aarch64 loop,
used for frames above 12 KiB, stores below an unmoved `sp`. Its fault can
lie up to the frame size from `sp`, outside the window. That is SD-1's safe
direction: the process ends on its signal without the line. The window and
its falsifiers are intrinsics'
([process lifecycle §1.9](../intrinsics/process-lifecycle.md#19-stack-exhaustion-row-sd-1)).

**Evidence for `qa` to allocate.** One end-to-end condition: a program whose
emitted function has a frame of at least two guard intervals, for example a
long vector literal whose elements are spilled across the allocation call,
and which recurses to exhaustion. Run it in `--run`, `--link` and the REPL.
In each mode the process must end on its stack-fault signal rather than run
on. A fixture's frame size must be confirmed from its disassembly. A
fixture whose frame stays under 4 KiB tests nothing. Whether the SD-1 line
also appears is row SD-1's cell, not this one.

## 8. Subordinate designs

| Subject | Document | Standing |
|---|---|---|
| Uniform reference counting | `uniform-counting.md` | **Built (S123 W2); W2 evidence adequate.** Reading U′: every binder owns, last-use move and in-place update at count 1 are the only retained rules, one ownership plan per body. The backend's one counting design. |
| S122 delivery record | `s122-closure.md` | Retired: anchors only, each pointing at its rule's current home; the record is in Git history. |
| Compilation entry shape | `compile-to-module.md` | The one entry's contract and phase order, constructor codegen, GOT emission, finalisation and publication, and its error contract. §8 and §11, per-function artefacts and the slot-checked disassembly (row PF-1): built in the uncommitted Phase 5 working tree. §18, intrinsic calls (one catalog-driven declaration per entry, values converted at the call, the Vec scalar and counted entries, the poll leaf as an address; row B18): S126 design, in the uncommitted Phase 5 working tree. |
| JIT/object convergence | `jit-object-convergence.md` | The convergence invariant, what may differ at the fixup boundary, and the falsifier that has no executing guard. §3: the JIT compiles every call far (built, row B13, `790f4c9a`). |
| Per-module GOT | `per-module-got.md` | The two-GOT model as emitted, and why it is shaped that way. |
| Module caching | `module-caching.md` | Cache keys, serialisation, invalidation, the load path. |
| Executable generation | `executable-generation.md` | `--link` mode. |
| RC discipline | `ring2-rc.md` | The calling convention as emitted, extern consumption, the IO extern's balance and the RC emission primitives. |
| Ownership codegen | `ownership-codegen.md` | The mechanisms that read ownership facts without deciding a count, and each one's disposition under Principle 27 (§0): confined atomicity retired at S123 W4, stack placement at S124 B1, value flattening at S124 B5 and the spark density axis at S124 B9. The borrowed-sibling carrier left at S124 B8 (§9). Also the reuse counters, the redefinition slots and the supporting contracts. |
| Transitive drop glue | `transitive-drop-glue.md` | One named drop function per concrete owning type; declaration-first construction; no depth cutoff, no shallow fallback. |
| Non-concrete release | `non-concrete-release-contract.md` | Category before operation, no fabricated concreteness, the IO node's release, and the S124 structural close: the census with its frame record, the constructor field channel, concrete binder types and the narrowings B4 left (B4′), all built (§7.3–§7.4, landed order §7.7). The lifecycle disposition and refusal frame stay open. |
| Binder identity | `binding-scope.md` | A binder is its slot, never its name. Delivered. |
| Binding-indirection consume | `binding-indirection-consume.md` | Retired (S123 W2); a stub kept for cited section numbers until those citations move. |
| S115 carrier and RC record | `s115-carrier-and-rc-sweep.md` | Retained S115 carrier-attribution and RC-leak evidence, the auto-curry emission totality table and the R4 mangle-family census. |
| Failed-member attribution | `s117-failed-member-attribution.md` | Retired: anchors only; the contract is `compile-to-module.md` §15. |
| IO trampoline / scheduling | `io-trampoline.md`, `io-scheduling.md` | The IO node and effect machinery, including `pure` codegen and `IO` as an ABI layout in the platform schema (`io-trampoline.md` §2.1, §1.5). |
| Lenient evaluation | `lenient-eval.md` | Spark admission (M-static default), the create-gate budget and depth decline, the IVar runtime contract, emission and IVar disposal; the S124 trace-extent decline (§2.3). Open depth/contention work is in `design/arch/backlog/performance.md`. |
| Trace codegen | `trace-codegen.md` | The backend's interior decisions for `(trace …)`: the traced set fixed by slot claims over the modules a form covers, carried per target (§1), an instance frame's name (§1.4), the trace extent (§2), constructor field types by declared parameter (§3) and the root's result (§4), all built; the S126 sequence of rows B18, TR-2, TR-1 and TR-3 (§5), with its cache-hit loader change (§5.1.1), in the uncommitted Phase 5 working tree. |
| IO trace contract | `archive/io-trampoline-trace.md` | The IO event taxonomy and its off-path performance bound — a live contract despite its location. |

## 9. S126 open work and its order

Designed in S126 Phase 3. Every row is in the uncommitted Phase 5 working
tree (read 2026-12-02). A row leaves when its change is committed. The cascades and their order are `arch`'s
(the S126 architecture review §7, and the rows' build orders in
[interfaces](../arch/interfaces.md#approved-changes-not-yet-in-source-s124)).

| Item | Authority | Design | Waits on |
|---|---|---|---|
| Inline stack probes at 4 KiB, set in `build_isa`; lands first | Row SP-1; register row R23 | §7.9 | nothing |
| Catalog-driven declarations, register classes at the call, Vec scalar and counted entries, the spark gate's truth value, the poll leaf as an address | Row B18 parts 1, 3, 4 | [compile-to-module](compile-to-module.md) §18 | `dev`(intrinsics)'s step of the B18 cascade |
| The trace form's begin, typed trace entries, the `Io` marker | Rows B18 part 2, TR-2, TR-1 | [trace codegen](trace-codegen.md) §5 | the same cascade; one bump with the row above |
| Division through its slot; robust `vec-get` and `vec-set` | Row RP-1; S126-Q1, Q2 | §7.1–§7.2 | `vec-set`: §7.3's measurement |
| The match fallthrough trap, the operator map and the `raise` module removed | Row PN-1; S126-Q5; review risk 3 | §7.4–§7.6 | §7.8's owed module row |

**Cache.** `CACHE_SCHEMA_VERSION` is 41 in the working tree (read 2026-12-02;
read the constant, not this line). Each S126 backend change-set above bumps it
once; two share a bump only when they land together (architecture review risk
7).

**Notes for `dev` from the S126 reading of source.**

- `compiler/trace_codegen.rs`: the wrapper's doc comment (around
  `compile_trace_wrapper_fn`) is attached to `emit_ro_data`, and it says the
  original pointer is an `iconst`; it is loaded from the originals buffer.
  The module comment's §"Nested-trace guard" describes the guard row TR-2
  removes. `compile_trace`'s `_modules` parameter is unread. All three go with
  [trace codegen](trace-codegen.md) §5.
- The design does not restate S124's landed record; it is in Git history at
  the S125 close (`cfb2eae1`).

### 9.1 Heap layouts are intrinsics'

Built at `e83adaf0` (S124 rows R10-9 and R10-10). The owner and the rule "one
defining module per layout" are
[heap layout owners](../intrinsics/heap-layout.md) §1–§2.

- The backend defines no ADT, closure or Vec layout. Its readers name
  `cranelisp_intrinsics::alloc::{HeapAdt, HeapClosure}` and
  `vec_runtime::{LEN_OFFSET, CAP_OFFSET, DATA_PTR_OFFSET}`.
- The Vec offsets are `usize`. `heap.rs` converts each once, in a constant
  context, to the `i32` codegen offset that `compiler/vec_codegen.rs` reads.
- Constants composed from these layouts keep their compositions and pins and
  read the intrinsics items, for example `compiler/apply.rs`'s
  `PURE_GLUE_ABS_OFFSET` ([release contract](non-concrete-release-contract.md)
  §5.5). The IVar count offset reads `HeapHeader::RC_OFFSET`.
- No layout value changed, so emission was byte-identical.
- **Residual.** A literal offset against an ADT, closure or Vec base evades a
  census of named constants. The falsifier is intrinsics'
  ([heap layout owners](../intrinsics/heap-layout.md) §4).

## 10. Cross-references

- `design/arch/bounded-contexts.md` §3 — the bounded context, boundary and
  invariants (authoritative over anything here)
- `design/arch/backend-keyed-consumer.md` — the keyed-consumer end state
  summarised in this document, and the `VarRef`/`ApplyRef` carrier sums
  consumed here
- `design/arch/concrete-boundary-type.md` — why the type the backend classifies
  has no variable case
- `design/arch/principles.md` — the principles cited above
- `crates/cranelisp-backend/AGENTS.md` — seam map, debug hooks, code conventions
- `crates/cranelisp-backend/src/` — the implementation, and the rustdoc that is
  the facade
