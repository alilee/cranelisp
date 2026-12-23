# Bounded Contexts — per-surface target shape

Owned by `arch`. This is the canonical statement of what each crate-shaped
surface is responsible for, why its boundary lies where it does, and what
crosses it. `sprints/METHOD.md` §1.1 lists the surfaces the triad is deployed to.

- **Exact Rust API** lives in each crate's rustdoc (crate-root `//!` plus
  per-item `///`); the generated `crates/{crate}/public-api.txt` is the as-built
  enumeration, governed by [the baseline discipline](AGENTS.md#public-api-discipline).
  This document does not enumerate items.
- **Interior mechanism** lives in the context's own `design/{context}/` documents.
- **Focused shared contracts** are linked from each section; they own their detail.
- **Invariant numbers are stable citation targets.** Source comments, tests and
  the [decision-label index](decisions/README.md) cite them as "§N invariant M".
  A retired number is never reused.
- Rulings cited as "Decision N" resolve through the decision-label index.

## Dependency direction

Cargo enforces this graph; an edge not listed here is a boundary change that
returns to `arch` and the user.

| Context | Workspace dependencies |
|---|---|
| `cranelisp-types` | none |
| `cranelisp-frontend` | types |
| `cranelisp-typecheck` | types, frontend (expression and type-expression builders) |
| `cranelisp-platform` | types |
| `cranelisp-intrinsics` | types, platform |
| `cranelisp-primitives` | types, intrinsics |
| `cranelisp-backend` | types, intrinsics, platform |
| `cranelisp-exe-bundle` | intrinsics, primitives, platform |
| binary (`src/`) | every crate above |

Two absences are load-bearing: backend and primitives do not depend on each
other in either direction (§4a invariant 3), and nothing depends on the binary.

---

## 1. Frontend — `crates/cranelisp-frontend/`

**Bounded context.** Source text becomes structured data. The frontend reads
source into S-expressions and builds the AST. It is purely structural: it knows
shape, never types, code or semantics. Every downstream stage consumes the same
well-formed tree whether the input came from a file, the REPL or a macro
expansion.

**In scope.**
- Lexing and parsing source into `Sexp` trees, including the comment-preserving
  reader and module-preamble capture.
- Quote and quasiquote desugaring — a pure syntactic rewrite.
- AST construction form by form, including `:Type` annotation pairing.
- Module-identity normalisation and structural-declaration extraction.
- `defmacro` parsing and macro-clause definition synthesis for the two
  consumers that prepare macro clauses (typecheck and the binary).
- Synthetic-span allocation for compiler-generated forms.

**Out of scope.** Type inference (typecheck); macro recognition and execution
(binary, over the types resolution primitive); module
loading (binary); code generation (backend); language definition (`spec`).

**What crosses the boundary.** Source text in; `Sexp`, AST values, `ParsedEntry`
transients and extracted declarations — all types-owned — out. The frontend
consults no symbol table and exposes no window types.
[Macro expansion ownership](macro-expansion-ownership.md) records why
recognition and execution live elsewhere.

**Invariants.**

1. **No type inference.** Frontend types are `TypeExpr` (syntactic), never
   `Type`, `Scheme` or `TypeId`. `parse_type_expr` returns `TypeExpr`;
   typecheck's `check_type_expr` resolves it.
2. **No code generation, no macro recognition or execution.** The frontend never
   names backend, primitives or intrinsics, looks up no macro entry and calls no
   compiled clause.
3. **`super` is resolved at parse, and stays told apart.** A spec's module
   is a `ModuleReference`: `Parent` holds the resolved parent path, `Path` a
   written one, and no spec holds the spelling `super`. The parser reads the
   written path through `cranelisp_types::ModuleReference::read`, the one
   reader of that spelling, with the parsing module's own path. Spec §8.4
   gives exports the import grammar, so one specifier parser serves both
   ([row MP-1c](interfaces.md#a-specs-module-is-a-typed-reference-row-mp-1c)).
4. **Synthetic spans are unique** within a session (`next_synthetic_span` is
   monotonic).
5. Retired — the expansion fixpoint bound is the binary's expand loop
   (§2 invariant 11, §6).
6. Retired — gap surfacing moved with recognition (§2 invariant 8).
7. **Public error and DTO types stay `#[non_exhaustive]`.**
8. **Form by form; a macro is defined before it is used.** There is no
   `defmacro` pre-pass. A use textually before its `defmacro` is an ordinary
   unresolved reference. The frontend's per-form output supports the
   source-order availability model in
   [macro availability](macro-availability-model.md); the frontend itself
   publishes nothing.
9. **`:Type` annotation pairing is wholly frontend-owned, in every position.** A
   `:Type` token binds the immediately following form and lowers with it into
   one `Expr::Annotate`; it is never a standalone atom. Sub-form positions pair
   inside the expression builders; top-level sequences pair in `build_forms`. A
   leading annotation with nothing to bind is a frontend parse error. Where the
   binary must split a form stream for its own orchestration it only selects
   which span is one form (§6); construction and validation stay here.
10. **Quote desugaring runs inside the form builders, in every position.** The
    reader lowers reader-quote syntax to `quote`/`quasiquote` forms and the
    builders rewrite them before AST dispatch, so no downstream stage sees a
    quasiquote form. The rewrite is idempotent. The structural reader-quote
    classifier is the single types-owned `quote_head`; the frontend fold and the
    binary's expansion shield both consume it.
11. **Import and export entries are classified one by one, and the bound name
    is derived here.** Each entry of a names list is
    classified independently (spec §8.3.11), imports and exports share one
    grammar and one entry type, and the frontend derives each entry's bound
    local name once so that no consumer reads a written spelling
    ([import and export entries](interfaces.md#import-and-export-entries)).
12. **The frontend owns the compilation nesting limit, and the AST build is
    its gate** (spec appendix C §C.7). `COMPILATION_NESTING_LIMIT` is the one
    number. The form builders count the tree they build, after expansion and
    quote lowering, and refuse past it with a located parse error, so code a
    macro wrote is held with written code. The reader and the quote lowering
    bound their own recursion with the same constant and refuse no form the
    gate would build. No later stage counts. Value, counting rule and grade:
    [row NL-1](interfaces.md#the-compilation-nesting-limit-row-nl-1).

---

## 2. Typecheck — `crates/cranelisp-typecheck/`

**Bounded context.** Untyped AST becomes typed AST plus settled symbol-table
state. Typecheck infers types, resolves traits and dispatch, monomorphises,
infers ownership summaries and checks match exhaustiveness. It carries no
session state and no cadence: the binary invokes it synchronously, one cluster
at a time.

**In scope.**
- Hindley–Milner inference over every AST variant; ADT exhaustiveness.
- Trait declaration, implementation checking and method resolution.
- Monomorphisation from the program's roots, including demand replay.
- Per-callable callee extraction and ownership summaries
  ([ownership inference](ownership-inference.md)).
- Checking a `defmacro`'s synthesised clause definitions as ordinary
  definitions when the binary prepares a macro checkpoint.
- Production of every codegen view and resolved identity backend consumes.

**Out of scope.** AST construction (frontend); code generation (backend); macro
execution, publication cadence, scheduling, module loading and REPL state
(binary); runtime helpers (intrinsics).

**What crosses the boundary.**
- **In:** a cluster's `ParsedEntry` list; a caller-supplied `SymbolTableAccess`
  window abstracting staging versus live tables; read-only `SymbolTables`, the
  session `ModuleAliases` and the prelude-fallback decision.
- **Out:** settled state written through the window; `CheckResult` (display
  information, warnings, unresolved return-polymorphic dispatch sites) or
  `CheckError` (a recoverable `Gap` or a located type error).
- **Entries:** `check_forms` (the cluster), `check_type_expr` (one type
  expression against a view; the platform loader pairs it with frontend's
  `parse_type_expr`) and `instantiate_demands` (replay of recorded
  monomorphisation demands, consumed when a REPL turn redefines a generic base
  or overload family). The
  demand carrier and instance identity are types-owned
  ([symbol-table lifecycle](symbol-table-lifecycle.md)); the replay rules and
  the Binary/int capture are in
  [monomorphisation §3.8](../typecheck/monomorphisation.md#38-instantiate-this-symbol-at-these-types--instantiate_demands).
- A **cluster** is the unit of non-macro typecheck atomicity: one REPL form, the
  contents of one `begin`, or a file's fully expanded non-macro forms. Signature
  registration then body checking is an ordering inside `check_forms`; no pass
  discriminator or accumulator crosses the boundary.

**Types originated here.** `SymbolTableAccess` and its two borrow guards are typecheck-owned because the
binary is their only consumer ([Principle 15](principles/15-facade-types-live-with-behavior.md));
the unioned `View` read surface is types-owned because it has several.

**Invariants.**

1. **No code generation.** Typecheck never invokes Cranelift and produces no
   machine code.
2. **No writes to live tables from `check_forms`.** Typecheck writes only through
   the supplied accessor and cannot distinguish staging from live. The binary
   owns staging, publishes it only on whole-cluster success and drops it on any
   error; on `Gap` it loads the dependency and retries the whole call against
   fresh staging. The live table is unchanged across any failure.
3. **One compilable predicate.** What backend may compile is the table's
   `codegen_targets()` projection. Typecheck authors entries that satisfy or
   fail it and keeps no parallel store.
   3a. Per-callable products that survive the cluster (checked body, codegen
   view, callees, ownership summary, minted instances) land on the staged
   declaration. Working state between the two internal passes lives in
   `check_forms`'s frame and is dropped on return.
4. **The call graph is typecheck-sourced**: callee edges are recorded on each
   callable during checking.
5. **Dispatch is resolved here.** Backend has no trait knowledge (§3 invariant
   10, §4a invariant 4).
6. **`generalize` collects trait constraints into `Scheme.constraints`**; a
   non-empty set marks a constrained template, monomorphised at its uses.
7. **Error rollback is the staging drop.** There is no snapshot/restore
   primitive. The type-variable counter is monotonic and is not rolled back.
8. **A missing module, or a member absent from another module, surfaces as
   `CheckError::Gap`** — the only cross-module concern typecheck has. The
   binary decides from live state whether to load or to report the member
   absent. It never blocks, schedules, loads or registers a
   module. It follows module aliases; it does not populate them.
9. **No session or scheduler dependency** — a pure function of its inputs.
10. **Module locality ([Principle 17](principles/17-module-locality-in-typecheck.md)).**
    Typecheck never iterates the universe of modules. Unqualified lookup uses
    the current module's view and follows import edges one hop at a time;
    qualified lookup probes one named module; implementation lookup follows the
    trait reference to its defining module and probes the one keyed shell; bulk
    introspection is current-module only. The walk is the types-owned
    `ResolutionScope`; typecheck supplies the first-hop view. Writes go through
    the accessor only. This is the structural precondition of invariant 2.
11. **Typecheck never sees a macro invocation.** Recognition, execution and
    checkpoint publication are the binary's, over the types resolution
    primitive and its own executor; `check_forms` receives fully expanded
    non-macro forms and holds no expander (§6;
    [macro availability](macro-availability-model.md),
    [macro expansion ownership](macro-expansion-ownership.md)).
12. **Concreteness is delivered here.** Cranelisp is rank-1 Hindley–Milner, so
    monomorphisation from the roots is complete: every callable backend compiles
    has a fully concrete scheme, and an unpinned type variable at a
    codegen-reaching value position is the located ambiguity error rather than
    a codegen input. Discovery-driven entry points (tests) are monomorphisation
    roots like `main`. Contracts:
    [concrete codegen boundary](concrete-boundary-type.md),
    [total concreteness](total-concreteness.md).
13. **Typecheck is the sole producer of resolved identities and codegen views.**
    Every statically resolved reference carries the storage identity under
    which it resolved; minting and the ambiguity check share one value-position
    walk. Contracts: [backend keyed consumption](backend-keyed-consumer.md) and
    [interfaces — method resolutions](interfaces.md#method-resolutions).
14. **Unresolved return-polymorphic dispatch crosses on `CheckResult`.** The
    types live with their producer because the binary is the only consumer; the
    binary raises the diagnostic at its two execution boundaries and backend
    does not interpret dispatch state
    ([design](../typecheck/return-poly-dispatch-signal.md)).

---

## 3. Backend — `crates/cranelisp-backend/`

**Bounded context.** Concrete typed bodies become executable code. Backend emits
Cranelift IR and produces in-memory code, object files and the cache pair. No
entry takes a mode: the mode is a property of the Cranelift module the caller
supplies. The crate has no cadence; compilations
with disjoint inputs may run concurrently.

**In scope.**
- IR emission for every language construct, including reference-count
  discipline and type-directed drop glue.
- In-memory artefacts with reclaim on drop; object files; cache read and write.
- Per-module GOT binding for cross-module indirection.
- `(trace …)` codegen: wrapper emission, traced-set discovery from the symbol
  tables and display-descriptor baking ([tracing](tracing.md)).
- Platform codegen: GOT-indirect dispatch against the DLL's exported table, the
  schema generator and layout hash, and the tag-guarded effect-name stamp
  ([platform interface](platform-interface.md)). Also the release unit: the canonical release of each owning entry of a platform's
  schema, keyed by the schema's own key text
  ([platform interface §6.2](platform-interface.md#62-backend-cranelisp-backend)).
- Effect-concurrency node construction ([effect concurrency](effect-concurrency.md)).

**Out of scope.** Inference and resolution (typecheck); scheduling and code
retention (binary); runtime helpers (intrinsics) and primitive bodies
(primitives).

**What crosses the boundary.**
- **In:** the module path, symbol tables, targets to compile, Cranelift module
  to emit into, and CLIF-capture flag.
- **Out:** the populated GOT slot for each compiled target, and returned
  artefacts (IR text, code size, duration, per-type drop-glue addresses). For
  a platform, each schema key with its release artefact (S128; not in
  source). On a cache hit, the binary calls `cache::load_cached_object` with its linker and
  cached module to obtain target addresses.
- **The public surface is what a consumer outside the crate uses.** The
  `compiler` module, with its `CompileContext`, and `primitives_inline` are
  crate-private. The crate has no artefact types, no cache-packet family and
  no heap layout structs: readers take the ADT, closure and Vec layouts from
  intrinsics (§4b invariant 2). `HeapCategory` and `classify` are public for
  the binary's result exit.
- The **caller composes the lifecycle owner**: backend names `Code` but never
  constructs it; the binary builds it from the `Jit` or `Linker` it owns
  and publishes it through the types table.
- **Minimal JIT-setup boundary.** The `Jit` boundary is constructor, module handoff, `define_symbol` and `Drop`.
- The GOT-population observer is an extension point; observer state is the
  binary's.
- Drop glue crosses by key, never by ambient lookup: the types-owned
  `drop_glue_symbol_name` names it per module and concrete type. Glue has no GOT
  slot because it is neither language-callable nor redefinable.
- The **cache is an implementation mechanism of this context**, not a separate
  one. Its sidecar is the serialized symbol table; its interior invariants live
  in the cache module rustdoc.

**Invariants.**

1. **One emission path for each kind of body.** `compile_to_module` is the
   sole entry that emits a callable. `compile_platform_releases` emits only
   canonical releases, from the same registry and through the same finishing
   code (user ruling, 2026-12-11, row HR-1c). Neither takes a mode: JIT and
   object differ only in the supplied module. A further entry returns to
   `arch`, and is admitted only if it emits through an existing emitter and
   takes no mode.
2. **Uniform consuming calling convention.** The conservative call transfers
   ownership of heap arguments; the callee owns its heap parameters.
   Constructors, user functions, trait methods, primitives, host-promised
   externs (including the named intrinsics that are their bodies) and platform
   functions follow the same rule. Every other named intrinsic has its own
   convention (§4b invariant 6). Ownership inference
   narrows from this point and never widens past it
   ([ownership inference](ownership-inference.md)).
3. **The GOT is the single home of callable addresses.** Backend writes the
   pointer to the target's slot; the lifecycle owner carries retention only.
4. **Backend trusts `codegen_targets()`.** A requested target outside that
   projection is a typed compilation error, never a synthesised body.
5. **Published-pointer reclaim safety.** Dropping `Jit` frees executable
   memory. Closures embed raw code and glue pointers from their owning
   compilation. The binary owns the guarantee that no derived pointer is
   reachable when the owner drops
   ([Principle 22](principles/22-published-pointers-have-retention-owners.md));
   backend relies on it and does not enforce it.
6. **One IR, two GOT resolutions.** Every emission imports the per-module GOT
   symbol; the JIT resolves it to the live table and the object file defines it
   as data. Backend does not branch on mode.
7. **Bare names, local linkage.** No entry-module special case; the linked
   `main` alias is the binary's.
8. **`Jit::define_symbol` is the one host-symbol escape hatch**, for
   host-promised externs whose body lives in the binary (§7). It forks no
   constructor and adds no registry.
9. **Reference counting requires static representation knowledge, so only
   concrete types reach codegen.** Heap classification takes a
   `ConcreteType`; there is no type-variable arm and no runtime representation
   guess, and a type whose representation is refused has no category
   ([heap classification](interfaces.md#heap-classification)). A concrete body realization carries its codegen view by
   construction. A binder's recorded type is concrete by representation,
   constructor field types are read at the reference's instantiation, and a
   residual is a located error owed by its producer
   ([the S124 close](concrete-boundary-type.md#312-the-s124-close--no-rc-operation-on-a-word-without-a-category)).
   Representation freedom beyond the one-word value model is a user-arbitrated
   language question raised in the
   [release-backend proposal](release-llvm-backend.md).
10. **Backend is a pure keyed-lookup consumer
    ([Principle 24](principles/24-resolve-once.md)).** Every identity arrives
    resolved and fully qualified; a carrier miss is a located codegen error,
    never a re-resolution, precedence walk or scan. The only by-name references
    are the fixed intrinsic catalog and the naming primitives.
11. **Every emitted frame of 4 KiB or more probes its extent before use, in
    every mode.** `build_isa` is the one ISA construction point and every ISA
    it returns emits inline stack probes, so stack growth faults on the
    thread's guard region and never writes beyond it. Frames under 4 KiB carry
    no probe. Backend owns the 4 KiB interval and no thread; each thread's
    guard is its creator's (§4b invariant 19, §6). A second ISA construction
    point, in any crate, returns to `arch`
    ([safety invariants](safety-invariants.md) R23;
    [backend §7.9](../backend/backend.md#79-stack-probes)).

**Effect concurrency.** Backend constructs poll-shape, launch and select nodes;
the arm is chosen by the effect's declared shape, never by a build feature. The
poll node is uniform regardless of resource role. Holding a deferred effect's
arguments alive across suspension is runtime-owned (§4b invariant 15).

---

## 4a. Primitives — `crates/cranelisp-primitives/`

**Bounded context.** Language-defined operations callable from user code through
the `primitives` module. They appear in a symbol table and are addressable as
values. Together with intrinsics this crate is the backend-emitted runtime
library; the binary is only its host. It is a leaf with no cadence and no trait
knowledge.

**In scope.** Scalar arithmetic, comparison and logic; conversions; string and
vector operations defined by the language; the static `PRIMITIVES_TABLE` and its
GOT; the declared ownership and ABI facts for each primitive.

**Out of scope.** Code generation (backend); backend-emitted call targets
(intrinsics); trait dispatch (typecheck and the standard library); session
mounting (binary).

**What crosses the boundary.**
- **Out:** one static, `PRIMITIVES_TABLE`, an `Arc<SymbolTable<(), ()>>` whose
  GOT backs every slot-dispatched primitive. The binary concretises it with the
  types `into_concrete` bridge at session start; the inner GOT is shared, so the
  process has exactly one primitives GOT.
- **In:** types vocabulary; the intrinsics allocator, blessed layout constants,
  typed counted-reference funnels, the String text reader
  `heap_string::read_string_as_str` (§4b invariant 4) and the two
  Vec-of-String operations (§4b invariant 17). Nothing from backend.

**Invariants.**

1. **User-callable surface.** Every populated entry is reachable as
   `primitives/<name>`. Adding, renaming or removing one is a language change.
2. **Symbol-table addressable.** A slot-dispatched primitive's slot holds its
   address, so an operator used as a value works like any function value.
3. **Uniform dispatch, structurally enforced.** Primitive calls follow the
   ordinary cross-module GOT sequence. Backend does not depend on this crate and
   therefore cannot name a primitive's extern function. Direct JIT symbol
   registration is reserved for intrinsics.
4. **No trait knowledge.** Backend's inline table maps a resolved primitive name
   to an instruction, never a trait, method and type to a name.
5. **Inline substitution is optional.** Backend may inline a known direct call;
   a slot-dispatched primitive's pointer remains the fallback for indirect use.
   A primitive realised only inline has no slot by construction (§7).
6. **Process-static lifecycle.** The table is built once and never invalidated;
   entries own no reclaimable code, so primitive-ness is a fact of an entry's
   origin and never of its code state; primitives are never cached and sit
   outside per-batch JIT reclaim.
7. **Language-driven evolution.** A primitive changes when the specification
   does; backend convenience belongs in intrinsics. The two runtime crates stay
   separate because a symbol's category is then its crate: one runtime crate
   left that category ambiguous, and intrinsics inside backend would put
   stable-ABI runtime code in the codegen context.
8. **Consuming convention at the extern boundary.** Every extern primary entry
   (`Realization::ExternShim`) takes ownership of every heap argument: it
   releases it or moves that same reference into its result; a heap result is
   transferred owned. A declared `Borrowed` mode or `IntoResult` flow is an
   analysis fact that static call sites adapt to; no primary entry realizes it,
   and there is no exception
   ([ownership inference §3.1](ownership-inference.md#31-class-a--abi-bearing-the-per-param-mode-vector)).
   Named intrinsics are not `ExternShim` entries and are outside this rule
   (§4b invariant 6).

**Rejected shapes** — each returns only with a new ruling:

- A per-batch primitives table and GOT. The addresses are process-stable, so
  rebuilding them per batch repeats identical work
  ([Principle 07](principles/07-single-source-of-truth.md)).
- A third "static GOT" category. A GOT in static memory is operationally the
  ordinary per-module GOT; a category would reintroduce the primitives branch
  in symbol resolution that invariant 3 removes.
- A primitive marker or extern-payload variant on backend's code carrier. The
  payload would duplicate the GOT's address or wrap only a name; the marker
  (`Code::Primitive`, adopted S68 and reversed by the user in S73) copied a kind
  fact into the lifecycle field, no match site did work on it, and it was the
  only reason primitives depended on backend. `tests/s68_primitives_uniform.rs`
  guards its absence.
- A CLIF-inspection fence for direct primitive calls. It checks one compilation
  path where the dependency ban forecloses every path
  ([Principle 18](principles/18-enforce-invariants-structurally.md)); the fence
  is `crates/cranelisp-backend/tests/no_primitives_dep.rs`.

---

## 4b. Intrinsics — `crates/cranelisp-intrinsics/`

**Bounded context.** Runtime support reached as stable-ABI call targets from
emitted code, plus a narrow Rust-path surface through which the sibling runtime
crate reaches intrinsics-owned representation and lifetime mechanics. Intrinsics
are not callable from user code, are in no symbol table and have no GOT slot.
The crate knows nothing of compilation, scheduling or the REPL: runtime
semantics depend only on the running program. It hosts the **runtime cadence** —
atomic reference counting, fork-join evaluation and the effect reactor — which
produces no handoff to any other cadence.

**In scope.**
- Heap model: allocation, the two-word header and the base-pointer convention.
- Reference counting, shallow release and the protocol-specific `consume_*`
  walks; `free_io_node`, the zero-count IO teardown beneath the typed handles.
- The typed counted-reference vocabulary (`handle::Owned`, `handle::Borrowed`)
  and the nine consuming funnels that take `Owned`
  ([design](../runtime/s119-typed-consume-funnel.md)).
- String and vector runtime; fork-join cells (`IVar`); the spark-budget gate.
- The IO trampoline, effect reactor, permit pools, launch supervision and the
  `HostCtx`/waker vtable ([reactor design](../intrinsics/reactor.md)).
- The program driver `cranelisp_run_program`, which returns only when no spark
  task is live in the process. It is entered from a host thread while no other
  host thread runs compiled code. Also the process-ending fault terminator
  (invariant 13).
- The runtime-switch source, its link-time capture and its install entry
  (invariant 18).
- The `(trace …)` runtime family and its display-descriptor layout.
- The fault guard at the platform-effect force site, and the process's trap
  handler with its install (invariant 14).
- The IO-observer registration point; observer state is the binary's.
- The published catalog `intrinsics_table()`.
- The one door into a platform: the version stamp is
  compared before the callbacks are built or the entry is called. The
  platform release map, its registration and the `release` callback
  ([platform interface §5.8](platform-interface.md#58-version-alignment-before-any-exchange),
  [§6.6](platform-interface.md#66-host-callbacks-and-retired-surface)).

**Out of scope.** Code generation; user-callable primitives; observability state
and diagnostics composition (binary); platform DLL loading (binary).

**What crosses the boundary.**
- **Out:** the `extern "C"` symbol surface named by the catalog; the Rust-path
  operations above; the observer registration API.
- **In:** types layout constants and identifiers; platform's IO tags, host
  context and effect-outcome types.
- An emitted-call entry states each parameter's meaning in its Rust signature:
  `Owned` or `Borrowed` for a counted reference, a typed pointer, count or
  truth value otherwise, and a bare word only for a value whose type the
  runtime never learns. Each parameter still crosses in one register, so the
  types change no emitted ABI. A fact the backend knows when it emits a call
  is carried by the entry it selects or by a parameter's type, never by a
  second word the runtime inspects.
  - The allocation and teardown entries are the exception and keep raw words:
    an allocation not yet initialised, or one whose count has reached zero,
    is neither `Owned` nor `Borrowed`. Typing them is separate future work
    ([ACT-0959](../../sprints/actions/ACT-0959-public-allocation-api-redesign.md)).
  - Platform entry signatures are raw ABI words (§5).
  - No public function returns a `'static` borrow of a runtime value: a
    `Borrowed` takes its lifetime from the holder of the word it was made
    from, and a child or a String's text lives no longer than the borrow that
    reached it.
- Primitives' private adoption, borrowed-projection and storage-transfer sites
  are a bounded, named trusted base, approved by the user on 2026-09-10 (the
  S122 primitives allocation proposal, Git history). The exact site sets and
  their guards are in the
  [shared trusted base](../runtime/s119-typed-consume-funnel.md#3-the-trusted-base-counted).

**Heap-argument conventions of the named intrinsics** (invariant 6). Two
populations, each with one source of its call convention:

- **Bodies of host-promised entries:** the Trace field accessors
  `cranelisp_trace_{name,params,result,children,nanos}`. The binary registers
  each as a host-promised symbol-table entry, so §3 invariant 2 governs their
  calls and this section does not restate it. Each body realizes that
  convention: an accessor releases the Trace and returns any heap field with
  its own reference.
- **Every other catalog entry that receives a counted heap reference** has
  the convention in the table.

| Entry | Convention |
|---|---|
| `cranelisp_trace_param_described`, `cranelisp_trace_exit_described` | Borrow the value. On the thread that records, the entry renders it into the trace frame; on any other thread it reads nothing and allocates nothing. The wrapper keeps the value and holds no formatted String |
| `cranelisp_collect_trace_described` | Borrows the body's value and returns a fresh `Trace`, owned by the caller, whether or not the form records; the emitting site releases the value after the call ([tracing §3.6](tracing.md#36-the-roots-result)) |
| `runtime/run_io` | Consumes the caller's tree; the trampoline it drives borrows that tree |
| `cranelisp_ivar_create` | Takes the thunk into the new cell. Only the force that claims the cell releases the thunk, after evaluation; the cell's teardown does not. The emitting site therefore sparks every cell it creates |
| `cranelisp_ivar_spark` | Borrows the cell; the spark task takes its own reference and releases it after its force |
| `cranelisp_ivar_force` | Borrows the cell; returns the stored value without an increment. The cell never releases the value, so exactly one force per cell may treat its result as transferred: the joining site's. The spark task's force discards its result |
| `vec-set-copy-counted`, `vec-push-copy-counted` | Borrow the source Vec; take the new element's reference, which the emitting site supplies; retain each copied element through the element glue the site passes; return a fresh Vec |
| `vec-set-copy-scalar`, `vec-push-copy-scalar` | Borrow the source Vec; the element is a word the Vec stores and never reads; return a fresh Vec |
| `vec-push-grow` | Takes the uniquely owned Vec and the new element, with its reference when it is counted; returns the same Vec |
| `runtime/dealloc`, `runtime/vec_drop_scalar`, `runtime/vec_drop_counted`, `runtime/free_io_node`, `cranelisp_ivar_dealloc` | Teardown tails, called only after the caller's decrement reached zero; they free the allocation rather than release a reference. `runtime/vec_drop_counted` first releases each live element through the element glue it is passed |
| `runtime/drain_discharge` | Takes a word and the discharge that releases what it owns; an emitted caller passes a zero-count block's base. The entry reads nothing through the word. Each pair's discharge runs exactly once, on the calling thread, before that thread's outermost drain returns, last recorded first. It is callable whenever the runtime can release a value on the thread, thread teardown included |
| `runtime/rc_dec_check` | Reads the count word; no ownership effect |

The backend selects the scalar or the counted Vec entry, and the `_int`,
`_float`, `_bool` or `_described` trace entry, from the static type at the
emitting site. `runtime/sleep_pollfn` is a poll function the reactor calls.
The remaining entries, the scalar trace entries and the form's begin, swap
and restore among them, take no counted heap argument.

**Invariants.**

1. **Runtime substrate only.** The dominant surface is emitted-call targets and
   trampoline operations. A Rust-path operation is admissible only with a named
   cross-crate consumer and `arch` approval of the public delta.
2. **Representation containment: one defining module per layout.** Each
   runtime heap layout is defined once, in its owning module of this crate;
   the two-word header is `cranelisp_types::HeapHeader`'s. A layout read
   outside its module is published there as named constants, and every
   reader, in this crate, the backend, primitives and the binary, reads those
   constants and writes no offset of its own. A layout with no outside reader
   stays private to its module; the String layout is one (invariant 4).
   Backend otherwise reads layout through named
   externs. [Heap layout owners](../intrinsics/heap-layout.md) lists each
   layout's owner and readers. Primitives builds and reads every ADT node, the
   Sexp and SList nodes of marshalling and the `Some` node of `Option Int`,
   through its one ADT node module (`crates/cranelisp-primitives/src/adt.rs`),
   at `alloc::HeapAdt`'s size and offsets
   ([primitives §2.4](../primitives/primitives.md#24-typed-abi-boundary)).
   The layout census reads intrinsics' sources only; a check that no other
   primitives source writes an ADT offset is primitives' control.
3. **Atomic reference counting.** Every increment and decrement is atomic, with
   an acquire fence on the free path before glue reads fields. Every Rust-path
   increment routes through `rc::rc_inc` (release ordering, the NFR floor)
   unless a stronger ordering is documented at the site. The one documented
   exception is the `IVar` spark increment, which stays sequentially consistent
   because the cell's count and state machine share one total order.
4. **The String layout is private to `heap_string`.** Backend performs every
   string operation as an extern call. A Rust-path reader in another crate
   takes a String's text through `heap_string::read_string_as_str`, whose
   result lives no longer than the borrow it is given; no item outside the
   module names a String offset, so an offset-based read does not compile.
5. **Closures embed their drop-glue pointer** beside the code pointer, so a
   closure released in another module needs no side table. The glue is
   backend-generated per lambda and null when nothing is captured by heap.
6. **Each named intrinsic has its own ownership convention.** Named intrinsics
   are outside `Realization`, so the uniform consuming rule for extern primary
   entries (§4a invariant 8) and the platform-function rule (§5) do not cover
   them. The bodies of host-promised entries follow §3 invariant 2; the
   conventions table above states every other entry's convention, and the
   backend site that emits the call matches it:
   `cranelisp_collect_trace_described` borrows, so its caller keeps the value
   and releases it. A convention binds the extern, not
   the Rust helpers behind it.
7. **The trampoline releases only the IO nodes it owns, each through the
   single IO teardown tail.** It borrows the caller's tree, which the caller's
   structural walk releases. Fresh-`Bind` descent acquires the inner and
   continuation references before releasing the parent structurally. A finished
   fresh node is released under the `SpineTransferred` disposition, which
   differs from `Structural` only by skipping a `Bind`'s transferred fields. A
   cancelled frame's drop guard releases its fresh owners structurally. No
   trampoline release is outer-allocation-only.
   [Ownership and disposal](../intrinsics/ownership-and-disposal.md) owns the
   per-tag field rules ([§6](../intrinsics/ownership-and-disposal.md#6-the-io-family))
   and the transitions, including the open abort-path leak
   ([§7](../intrinsics/ownership-and-disposal.md#7-trampoline-ownership-transitions)).
8. **No state across sessions, and no reset seam.** The allocation counters are
   process-lifetime evidence. The absence of a public reset is deliberate: a
   reset could zero the only evidence the allocation-parity check has.
   Consumers needing a window snapshot and subtract.
9. **Backend-driven evolution and deliberate dispatch asymmetry.** Intrinsics
   resolve by name through direct symbol registration; primitives dispatch
   through a module GOT. Intrinsics are not a module, and forcing them through a
   synthetic one would invent a module with no user-visible surface.
10. **No type names at the public surface.** The crate operates on heap words
    and marshalling tags.
11. **The catalog is flat and self-published.** `intrinsics_table()` returns
    `name → (parameter register classes, result class, pointer)` records. A
    register class is a word, a float or a truth value; a row derives its
    classes from its function's pointer type, so a row cannot disagree with
    its function. The pointers are read at three resolution points — JIT
    construction, cache-hit linking and the linked executable. Backend's one
    declaration loop builds every import signature from the classes; a
    codegen site names an intrinsic by string and declares no signature of
    its own. It is a
    function rather than a static to avoid an `unsafe impl Sync` over raw
    pointers. The catalog's own name-set test owns the entry list; no count is
    restated here. Host-promised externs (§7) are not catalog entries.
12. **The `(trace …)` runtime is an intrinsic family** published through the
    catalog and working in every mode, including linked executables. The value
    formatter is a pure walk of a backend-baked descriptor and the heap value,
    with no symbol-table access; a wrapper's entry runs it only on the thread
    that records, so a wrapper that does not record allocates nothing.
    - **A form is one bracket.** `cranelisp_trace_begin` decides once whether
      the form records and returns the form; every swap and the one collect
      take it. The backend emits the same sequence for every form and never
      asks whether it records. A form entered while a trace is active returns
      an unrecorded `::untraced::` root and raises nothing.
    - **The swap owns the site's buffers.** A recording form's swap is the one
      writer of a site's `originals` buffer; `wrappers` is read-only data;
      emitted code writes neither.
    - Discovery and baking are backend's; the binary hosts no trace runtime
      ([tracing](tracing.md)).
13. **A fault ends the process.** Every fault kind enters one crate-private
    terminator, which claims termination once per process, flushes buffered
    standard output, writes one report to stderr and exits. Nothing runs on
    the faulting thread afterwards, and a fault on a worker or detached strand
    ends the process from that thread; there is no error slot, no fork-join
    ferry and no protected call ([safety invariants](safety-invariants.md)
    R13). The interior is `design/intrinsics/process-lifecycle.md` §1.
    - **The fault kinds are runtime-owned:** a platform dispatch fault
      (invariant 14), a Rust panic inside runtime code, the reactor's
      `OneShot` backstop, a configuration fault, and a platform release for a
      key the release map does not hold (invariant 20). Stack exhaustion shares
      the termination claim (invariant 14). Language code has no fault
      source: no primitive raises, and each reports failure in its result
      type (`spec/12-runtime.md` §12.7.2; `div-i64`, `vec-get` and `vec-set`
      return `Option`). Intrinsics exports no entry that ends the process,
      and emitted code calls none. A compiler defect detected outside
      intrinsics ends the process without the terminator's report: the
      emitted match fallthrough traps, and primitives' unknown-tag arm
      aborts.
    - **No mode distinction.** The terminator reads no mode or host state; the
      REPL, `--run`, `--test` and linked executables end identically, and the
      REPL host does not intercept a fault
      ([Principle 11](principles/11-single-pipeline-mode-parameters.md)).
    - **One report under concurrency.** The first entrant reports and exits;
      later entrants wait for the process to end. Which concurrent fault is
      reported is unspecified: a sequentially-first report would need the
      join-side ferry this rule removes.
    - **The report is the fault's.** Output buffered before the fault is
      flushed before the report. A diagnostic exit hook must not replace the
      fault's report or status; the allocation-parity check stands down
      instead of aborting on the leak a fault exit legitimately leaves
      (§12.7.8).
    - **A Rust panic inside runtime code is a defect and terminates:** the
      detached-strand `catch_unwind` is a terminating arm, and elsewhere an
      unwind cannot leave an `extern "C"` entry.
    - **No exit constant is published.** The compiler test runner's
      supervisor classifies an ended child by its exit status or signal and
      its final stderr line, and isolates a test that ends its process by
      process, not by catching it ([test discovery](test-discovery.md)).
14. **A platform fault ends the process through the terminator.** The guard
    at the single effect force site keeps the signal half host-side, reads the
    DLL-returned effect outcome and the effect name carried on the node, and
    reports a dispatch fault through invariant 13's terminator. The report is
    one unprefixed line naming the effect, in every mode (§5 invariant 9).
    **The trap dispositions are process state with one owner, this crate.**
    The guard installs its handler once per process, records the actions it
    replaces and never restores them; a call changes only its own thread's
    jump context, so one call's return cannot remove another thread's
    protection. **The handler is installed before the first language frame in
    every process:** the binary calls `panic::install_trap_handlers()` first in
    `main`, and a linked executable's startup stub reaches the same install
    through `cranelisp_install_runtime_switches`, its first call (invariant
    18). **An unarmed trap recognised as stack exhaustion is reported in one
    line and ends the process on its signal, before any other unarmed trap is
    forwarded.** The line is the same in every mode, shares invariant 13's
    termination claim and, being written in signal context, flushes no
    buffered output. A trap on a thread with no context armed that is not
    exhaustion is forwarded to the recorded action
    ([process lifecycle §1.8](../intrinsics/process-lifecycle.md#18-the-trap-guard-one-disposition-armed-per-thread),
    [§1.9](../intrinsics/process-lifecycle.md#19-stack-exhaustion-row-sd-1)).
    - **Recognition is from the trap alone:** the fault address lies within a
      fixed window of the interrupted stack pointer. The window is this
      crate's constant; no other context supplies a bound or a probe fact.
      Asserted, with the named falsifiers of
      [interfaces row SD-1](interfaces.md#the-exhaustion-diagnostic-row-sd-1).
      An exhaustion the window misses is forwarded and the process still
      dies on its signal, without the line.
    - **The handler needs an alternate signal stack on the trapping thread.**
      Rust's runtime gives one to every thread it starts, which covers the
      compiler process. A linked executable has no Rust runtime start, so
      the install gives one to its calling thread and to each worker it
      creates. Only the handler runs on that stack (invariant 19).
    - **Measured** by
      `crates/cranelisp-intrinsics/src/io_guard/tests.rs::stack_exhaustion_writes_the_line_and_dies_on_its_signal`
      and `::a_thread_given_an_alternate_stack_reports_its_exhaustion`, each
      with a planted leg, and the control
      `::a_null_dereference_dies_without_the_exhaustion_line`; in every mode
      by the `s125_stack_exhaustion_*_reports_stack_exhausted` cells of
      `tests/spec_12_runtime.rs`. `arch` read these cells on 2026-12-01 and
      did not run them.

    No other workspace code writes these dispositions; the binary calls the
    install and writes none: measured by the census
    `src/expander/trap_dispositions_tests.rs::trap_dispositions_are_written_only_by_the_intrinsics_guard`.
    Overlapping platform calls are measured by
    `tests/platform_errors.rs::overlapping_platform_trap_reports_fault_without_signal_death`.
    An out-of-tree platform library that installs a handler for these
    signals is not seen by any check.
15. **Argument lifetime across suspension is runtime-owned.** A reactor-deferred
    effect's baked arguments stay alive until the reactor resolves the effect
    by completion or cancellation. Each force of a poll-shape node holds its
    own reference on the node's state closure and runs the poll function on
    its own copy of the closure's state, so every force starts from the
    constructed state and the published closure is never written
    ([safety invariants](safety-invariants.md) R20). The force releases that
    reference and its copy exactly once, on the same two paths that release
    the permit; the node's own reference is released at the node's teardown.
    The copy borrows the baked arguments, which the closure owns. Backend's
    obligation is unchanged: it emits data and does not model when the runtime
    polls. A leaf author's rule is unchanged: the result slot is zero on a
    force's first poll. A
    compile-time suspension transform is deferred
    ([effect concurrency](effect-concurrency.md)).
16. **Deep release is type-directed; every displacement and typed-context exit
    has a named owner.** The header stays two words, so there is no generic deep
    release of an untyped word: `consume_shallow` is shallow and each
    `consume_*` owns one known layout. Generated values are released by
    backend's type-directed glue at any depth: glue hands a nested release to
    the thread's drain, `runtime/drain_discharge`, so stack use does not grow
    with a value's depth. Replacement inside generated code
    (a tail-call parameter overwrite) releases the superseded value through the
    same glue unless ownership moves forward. A forced `Pure` retains its
    payload for the result while the node keeps its own reference, so a repeated
    force is valid. The binary's result seam and the linked startup stub own
    release after observation. A header type word is rejected: it would tax
    every allocation to solve an enumerable set of typed exits. Register:
    [safety invariants](safety-invariants.md); seam detail:
    [total concreteness](total-concreteness.md).
17. **Vec-of-String crossing.** Primitives' `split` and `join` reach the vector
    layout owner through exactly two Rust-path operations,
    `vec_strings_from_owned` and `with_vec_strings`. They are absent from the
    catalog, are never emitted call targets and expose no offsets. Their
    `unsafe` caller obligations — transferred references, initialise-before-
    publish, the bounds checked before a slice is formed, and a non-escaping
    non-owning read — are stated in their rustdoc. String semantics stay in
    primitives.
18. **Runtime switches have one source, baked into linked executables.**
    Intrinsics reads its `CRANELISP_*` runtime switches only through
    `runtime_switches`, a closed member set. In the compiler process it reads
    the process environment after the binary's supply (§6). At `--link` the
    binary embeds the opaque bytes of `capture_runtime_switches`; the startup
    stub passes them to `cranelisp_install_runtime_switches` as its first call,
    and the source then answers only from that capture, so a linked runtime
    never reads its own environment. Intrinsics owns the names and the
    encoding; the binary never names a switch or parses the format
    ([Principle 07](principles/07-single-source-of-truth.md),
    [Principle 02](principles/02-narrow-interfaces.md)). Installing after the
    source has answered a read, after the worker pool exists, or from a
    malformed capture ends the process.
    - **A table, not environment mutation.** Setting baked values into the
      executable's environment would leave the runtime reading its
      environment, show platforms compiler values in place of the caller's and
      leak them to child processes. A linked program sees its launch
      environment only through a platform.
    - **The worker pool is sized at install** from the machine's available
      cores, so `rayon` reads no `RAYON_NUM_THREADS`; no pool size is baked
      (`repl/spec/00-cli-invocation.md` §0.8).
    - **Census.** Members are the `std::env` reads of the intrinsics `alloc`,
      `diagnostics`, `ivar`, `rc` and `reactor` modules
      (`design/intrinsics/process-lifecycle.md` §2). A reader in another crate
      linked into the executable joins this source.
      `cranelisp_types::ownership_analysis_off` stays outside because it is
      read only at analysis time; falsifier: a linked-runtime path that calls
      it.
19. **Worker-pool threads keep the host's default stack guard.** Intrinsics
    creates the worker pool (`runtime_switches`). It sets no guard size on a
    thread and runs no language code on a stack it allocated itself. The
    alternate signal stack it gives a linked executable's threads (invariant
    14) runs only the trap handler, above its own guard page. Emitted
    frames probe at a 4 KiB interval (§3 invariant 11), a backend constant
    this context cannot see, so a change that does either returns to `arch`
    first. Asserted, with a named falsifier
    ([safety invariants](safety-invariants.md) R23).
20. **A platform's release is served from one map, by schema key** (S128,
    row HR-1). An entry holds the release and what keeps its
    code mapped as one value, and a release in flight holds that retention
    for its own duration
    ([Principle 22](principles/22-published-pointers-have-retention-owners.md)).
    A Rust caller registers a release only with an owner; the owner-less case
    exists only behind the C symbol the linked start calls, for code in the
    executable's own text. The callback takes a block whose count the platform
    took to zero, restores the count to one and enters the canonical release,
    so each concrete type has one release body
    ([Principle 07](principles/07-single-source-of-truth.md)). It holds no
    lock while the release runs. The key is opaque text and is never parsed
    (invariant 10). An unknown key ends the process (invariant 13). Interior:
    [platform host](../intrinsics/platform-host.md).

---

## 5. Platform — `crates/cranelisp-platform/`

**Bounded context.** The shared interface contract between the host binary and
platform DLLs; both link this crate. It defines the C-ABI types, safe wrappers
over them, the layout constants both sides agree on, and the macro DLL authors
use to publish a manifest. It owns no session state and no cadence; its only
state is per-DLL write-once globals initialised at load (the allocator slots
and the parsed schema).

**External audience.** This is the only implementation crate with out-of-tree
consumers. DLL authors depend on it alone, so it re-exports the types-owned
vocabulary they need — for example `SchedulingClass`, `PlatformError`, the
concurrency descriptor vocabulary and `GOT_TABLE_SIZE` — under
[Principle 15](principles/15-facade-types-live-with-behavior.md)'s
external-audience exception.

**The three exports.** A platform exports its ABI stamp and exactly three
things: its GOT (one slot per effect in manifest order), its manifest and its
schema with a layout hash, each namespaced by platform name. The crate builds both a dynamic library for live
sessions and a static library for linked executables: same exports, two
binders. **The DLL builds the GOT (its facts); the host builds the symbol table
(its invariants).** Platforms author no schema dialect and export no function
names; dispatch is slot-indexed. Canonical contract:
[platform interface](platform-interface.md); interior design:
[platform design](../platform/platform.md).

**In scope.** `#[repr(C)]` contract types governed by `ABI_VERSION`; transparent
wrappers over the one-word value representation, including the tag-or-block
view of an ADT word; shared layout constants and IO tags; `declare_platform!`; host-side manifest conversion; the schema parser;
poll-leaf authoring support.

**Out of scope.** DLL lifecycle, the load path and the `/platform-schema`
command (binary); the trampoline (intrinsics); the schema generator and layout
hash (backend); type-signature parsing (frontend and typecheck, driven by the
binary); ADT declaration — a platform's data types are ordinary modules
referenced by qualified name.

**Contracts stated here.** The user approved the ABI 13 statements below (the
stamp, the view, release by type) on 2026-12-11, and on 2026-12-12 the ABI 14
statement that the view reads the type's case from the embedded schema.
- **The calling convention, the value encodings and the callbacks are this
  implementation's**, stated in
  [platform interface §5.6–§5.8 and §6.6](platform-interface.md#56-the-calling-convention-and-the-value-encodings).
  The language specification requires only the `IO` return, that no function
  crosses, and the ownership responsibility (`spec/10-io.md` §10.10; user
  ruling, 2026-12-11).
- **A heap value crosses as its allocation base.** Whether an ADT word is a
  tag or a block's base is decided by its type's
  [representation](interfaces.md#sum-type-representation), which the wrapper
  reads from the embedded schema; the wrapper's view carries the two cases,
  so a field read on a tag does not
  compile. Wrapper increments and decrements match emitted-code atomicity, and
  a tag counts nothing. `CLOwned<T>` is the ownership wrapper; the
  consuming conversion follows the consuming convention.
- **A platform function consumes its heap arguments.** The caller transfers
  its reference to every heap parameter and does not release it after the
  call; the function releases each parameter or moves that reference into its
  result, such as the Effect thunk it returns. This is the
  conservative convention of §3 invariant 2. Mode vectors never cross this
  edge ([ownership inference §3.1](ownership-inference.md#31-class-a--abi-bearing-the-per-param-mode-vector)).
- **The schema is a machine-written artefact**, generated from the loaded
  platform's tables and embedded by the platform. The host never takes schema
  text from the DLL: at load it regenerates, hashes and compares. `--run` and
  linked executables refuse a mismatch; the REPL warns and loads, because it is
  where the artefact is regenerated.
- **`ABI_VERSION` is the single layout gate**
  ([Principle 14](principles/14-ffi-layout-discipline.md)). Any layout-affecting
  change to a contract struct, to a constant a DLL reads by offset, or to a
  constant a DLL compiles in that fixes a shared layout or a crossing word's
  meaning (`GOT_TABLE_SIZE`; the word below which no block's base lies and
  the numbering of the representation cases, both read through
  `cranelisp_types::SumRepr`) bumps it; a transparent
  wrapper or method alone does not. The current value and the
  per-version history live in the `ABI_VERSION` rustdoc only.
- **The effect call is a poll-based async C ABI.** The platform is a leaf that
  owns *what*; the host owns *when*. Each effect is independently blocking or
  poll-shaped through its concurrency descriptor. Resource scheduling flows
  through the host's `HostCtx` vtable (register, acquire, retire); release is
  trampoline-owned and cancellation never re-enters the poll function. Resource
  role is a compile-time fact. Resource handles are opaque to the trampoline and
  ordinary ADTs to the program.
- **`HostCallbacks` is the host heap's surface and nothing else:** two
  allocation entries, a free of one block by its base, and a release of one
  value by its type. It is built in one place inside intrinsics and reaches a
  platform only through the door that has compared the stamp (§4b).
- **The platform counts; the host allocates, releases and frees.** The
  platform crate decrements a count itself and hands a value whose count it
  took to 0 back to the host once, so the allocator's ledger sees every
  release. A string goes through the free entry. A value that can refer to
  others goes through the release entry with its schema key, and the host's
  generated release for that concrete type releases what it refers to and
  frees it. The host registers that release before any compiled code can call
  the platform (§6). The platform walks no value, deallocates no block and
  does not assume it shares the host's allocator
  ([platform interface §5.7](platform-interface.md#57-ownership-and-release-who-does-what)).

**Invariants.**

1. **Platform function pointers live in the platform module's GOT**, which wraps
   the DLL's exported table in place; the slot is the manifest index. A loaded
   platform is a synthetic module whose callables carry a platform-effect origin
   with their scheduling class and poll shape. The binary retains the DLL handle
   for the session.
2. **Stable C ABI, aligned before use.** Contract structs are `#[repr(C)]`. A
   platform exports its ABI version as data in a form that never changes.
   Each loader reads it first and refuses a platform whose stamp is absent or
   different, before it calls the platform or passes it anything. The check
   and the call are one intrinsics function, so no loader can order them
   otherwise.
3. **No closure crosses the boundary.** The boundary is poll-in, wake-out. There
   is no host-mediated closure call and `HostCallbacks` will not grow
   reference-count entries: the free and release entries take a block whose
   count the platform has already taken to zero, and neither raises or lowers
   a count the platform holds. An uninvertible synchronous C dispatcher is
   handled inside the platform in its own language.
4. **One word representation per wrapper type**, agreed with intrinsics; strings
   are intrinsics-allocated.
5. **Host callbacks are installed once per loaded platform**, when the host
   calls its manifest function, and are never rewritten.
6. **No DLL unloading mid-session.** This bounds the crate's deliberate leaks and
   keeps slot pointers valid.
7. **Concurrency facts are declared by the DLL and consumed by the host.** The
   loader lifts the scheduling class and poll shape onto the callable; runtime
   permits flow through the vtable, never on values.
8. **No resolved type identifiers at this surface.** Signatures cross as text and
   are resolved by the binary's loader.
9. **A fault in a blocking effect ends the process with a report, never a raw
   signal.** A Rust panic is caught DLL-side, because each dynamic library
   carries its own panic runtime, and crosses as a returned effect outcome; a
   hardware trap is caught by the host's signal half. Intrinsics reports
   either through the terminator (§4b invariant 14). The effect name travels
   with the effect node, stamped by backend only when the returned node is an
   effect node; an unstamped node degrades to an unknown name. No
   `PlatformError` carries a dispatch fault. A defect in a poll function, a
   panic or a trap, ends the process without attribution: the poll path
   carries no fault value and runs outside the trap guard
   ([poll-leaf authoring](../platform/poll-leaf-authoring.md)). The report is
   implementation behaviour (`spec/12-runtime.md` §12.7.6), so no guard is
   owed there.

---

## 6. Binary / int — `src/` + `crates/cranelisp-exe-bundle/`

**Bounded context.** The integration layer wires the other contexts into a
deployable compiler and a working REPL. It hosts three cadences, coordinates
their handoffs, owns all development tooling and is the only context that knows
the concrete carrier of compiled code. `src/` and the exe-bundle are one surface
for design, development and review. Interior design:
[binary design](../int/int.md).

**Host-client of the runtime.** The binary constructs nothing inside the effect
runtime. It calls the single program driver and configures no reactor policy;
the runtime lives in intrinsics because a linked program contains no `src/`.
The compiler's own scheduler is a separate concurrency axis and is this
context's. The only runtime-facing code here is the host-promised externs that
must read live session state.

### 6.1 Internal cadences

- **Compilation.** Workers claim work packets, publish results into
  compilation-scoped state and notify the scheduler. Closed loop; no external
  clock.
- **REPL.** Turn-based: one prompt, one parse, one submission, one display. It
  owns input, slash commands, formatting and the diagnostic surface, not
  compilation state.
- **Watcher.** Open loop: the operating system dictates its timing. Captured
  changes cross to the REPL at a poll point and become re-register requests.

### 6.2 Inter-cadence handoffs

- **REPL → compilation:** submit and wait on a terminal signal. A worker that
  meets a missing dependency drops its stack-local cluster state, registers the
  dependency, returns its thread to the pool and is requeued when the dependency
  is ready; nothing is parked in shared maps.
- **Compilation → REPL:** a displayable result or an error.
- **Watcher → REPL → compilation:** file changes are polled at prompt boundaries
  and never interleave with input.

The runtime cadence inside a running program produces no handoff.

### 6.3 Within-cadence access

Each cadence reaches shared state only through handles scoped to it. There is
no ambient session handle that any consumer may reach into; REPL, compilation
and watcher state cannot cross-contaminate.

### In-scope

- The cadences, scheduler and worker pool; module loading; the cache writer;
  save and source regeneration; the file watcher; CLI parsing.
- The concrete code carrier, the retention pool for displaced code and DLL
  retention.
- **Staging and publication policy.** The binary owns the staging table handed
  to typecheck, the gap-retry loop, and the choice of publication decisions the
  types table executes ([symbol-table lifecycle](symbol-table-lifecycle.md)).
  Candidate work is isolated until publication
  ([design](../int/int.md#67-public-candidate-exposure--the-export-closure-gate)).
- **Macro execution and source-ordered checkpoints.** The binary owns
  macro execution and the expansion loop that runs before `check_forms`.
  Each direct or expansion-produced `defmacro` is prepared, compiled and
  published as one module-local checkpoint before later forms expand. A failed
  checkpoint exposes nothing; a successful one survives later failures.
  Same-module non-macro definitions are unavailable at expansion. The walk
  shields quoted subtrees, qualifies references and never binders, and only
  selects annotation spans for the frontend (§1 invariant 9). A committed
  checkpoint's redefinition effects are carried on the orchestrating stack and
  settled exactly once; they never enter a scheduler mailbox or shared map and
  are not retry state. A macro clause is user code, so a panic during
  expansion ends the process like any other (§4b invariant 13;
  `spec/12-runtime.md` §12.7.2); no entry contains it, and a macro that
  panics on its input ends the REPL, including under the embedded agent's
  pre-flight validation. A hardware signal in a clause is not a panic and
  keeps the expander's signal recovery.
  Contracts: [macro availability](macro-availability-model.md),
  [macro expansion ownership](macro-expansion-ownership.md),
  [quote shield](../int/int.md#66-pass-1-quote-shield).
- **Macro clause ownership is pinned, not inferred.** A clause receives an owned
  argument list and returns an owned result, so the binary clears any inferred
  ownership summary from a synthesised clause before publication; two clauses
  of one macro could otherwise demand opposite host protocols
  ([design](../int/macro-turn-ownership.md)).
- **Development tooling.** Observability ring buffers and introspection.
  Introspection is REPL-only: its store does not exist in batch modes, and
  anything the compile pipeline reads lives on the symbol table
  ([introspection ownership](d1-introspection-repl-only.md)). On a cache hit,
  display records are rehydrated lazily from the backing source file and are
  never cached. The explicit run mode, not the presence of introspection, is
  what mode-conditional behaviour reads.
- **Ordered definition results.** A REPL turn that publishes several definitions
  reports each in emitted order from a stack-local receipt of exact identities,
  without scanning the table. Each binding renders through its ordinary
  declaration classification, so a macro stays a macro in its echo.
- **No callable is left broken.** The redefinition guard refuses at compile
  time a language-type change whose target has a blocking dependent
  (`repl/spec/18-redefinition.md` §18.1), so no publication leaves a callable
  broken and no compiled call reaches a trap. The broken state has no
  representation ([Principle 20](principles/20-model-invariants-by-representation.md);
  [symbol-table lifecycle](symbol-table-lifecycle.md);
  [session transaction §5.2](../int/session-transaction.md#52-no-symbol-is-left-broken)).
- **The compiler test runner**: a supervisor in the client's process and a
  test child of the same binary, restarted after a test that ends it
  ([test discovery](test-discovery.md)).
- **The environment supply.** At startup, before any thread starts and before
  the earliest reader, the binary reads the project `.env` and the user file
  under `~/.config/cranelisp/` and sets each admitted key that the process
  environment does not define. Precedence is process environment, then
  `.env`, then the user file. Admitted keys are the `CRANELISP_` prefix plus
  `NO_COLOR`, `ANTHROPIC_API_KEY` and `OLLAMA_API_BASE_URL`; injected keys are
  inherited by child processes, including the system linker. Interior:
  [environment](../int/environment.md).
  - The process environment stays the single source every library crate
    reads; no library crate reads a configuration file
    ([Principle 07](principles/07-single-source-of-truth.md)). After the
    supply the environment does not change, so a crate may memoise a read; a
    read does not become a parameter.
  - `std::env::set_var` is `unsafe` on edition 2024 and sound only while no
    other thread touches the environment, which the startup placement gives.
  - File locations and one disable switch are set only from the process
    environment, never from a file, so the suite's repository-level
    declaration keeps a developer's files from changing test results or
    reaching a live agent endpoint.
  - The environment and its files are the only channel for agent provider,
    model and key settings (`repl/spec/17-embedded-agent.md` §17.10);
    `Cranelisp.toml` stays the project's directory configuration, and
    project-level agent configuration extends these keys rather than adding a
    second channel.
- **Synthetic-module bootstrap**: mounting the primitives table, seeding the
  `Option`, `Pair` and `Result` types, and publishing the host-promised
  `discover-tests` extern whose body reads live session state
  ([test discovery](test-discovery.md)).
- **The platform load path** and the `/platform-schema` command
  ([platform interface](platform-interface.md)). Both loaders, the session's
  and the linked start, enter a platform through intrinsics' one door, and a
  refused platform leaves no table wrapping its GOT.
- **A loaded platform's releases** (S128, row HR-1). The
  binary owes each loaded platform's releases and registers them at one
  settle, before any driver run, each with the code handle that keeps its
  unit mapped; the linked start registers them before `main`. The settle is
  part of the one readiness step every driver run requires, so a driver run
  without it does not compile. A macro clause runs before the settle
  ([platform interface §2.1](platform-interface.md#21-open-points);
  [io integration §2.7](../int/io-integration.md#27-releases-owed-at-load-registered-before-execution)).
- **Exe-bundle:** force-linking the runtime crates and the startup stub. It
  holds no logic of the platform release path: it force-links intrinsics'
  registration door.

### Out of scope

Parsing (frontend); inference (typecheck); emission (backend); runtime helpers
and primitives (§4b, §4a); the platform ABI (§5).

### What crosses the boundary

- **In:** the public surface of every other context.
- **Out:** nothing to another crate — this is the application root. The
  root library's session surface serves its own binary target and tests; it has
  no generated baseline, but a public change still takes the
  [public-API gate](AGENTS.md#public-api-discipline). The exe-bundle exposes a startup stub to the system
  linker only; its force-link re-exports and startup hooks are a
  [guarded baseline](AGENTS.md#baseline-diff-discipline-sprint-67-close).
- **Windows:** cadence-scoped and never exposed.

### Known architectural constraints

- **One pipeline, mode as a parameter
  ([Principle 11](principles/11-single-pipeline-mode-parameters.md)).** REPL-only
  facilities are side effects gated in the REPL arm and provably inert
  elsewhere; they reuse the shared pipeline functions against an isolated
  substrate rather than forking them.
- **One program driver.** `--run`, the REPL, the test child and linked
  executables all reach the runtime through intrinsics' `cranelisp_run_program`,
  which returns the
  program's result word. A fault during the run ends the process through the
  terminator (§4b invariant 13), so a return is always a completed run and no
  mode carries an error branch of its own. On return no spark task is live in
  the process, so the exit-time counters, the REPL's `/mem` window and the
  retention of a turn's code read a settled runtime and no mode adds a wait of
  its own. Every caller is a host thread, never a spark task or a `rayon`
  worker, and no other host thread runs compiled code while the call runs
  ([row DQ-1](interfaces.md#the-driver-returns-quiescent-row-dq-1)). Int keeps
  both. `--run`, REPL startup and the linked stub meet the second by ordering. A
  REPL turn and the test child meet it structurally: running compiled code
  requires the readiness value that only the wait for no load in flight returns
  ([int §7.1](../int/int.md#71-cache-hit-flow-inside-register_module), *No load
  in flight*; [io integration §1.3](../int/io-integration.md#13-no-other-host-thread-runs-compiled-code-during-a-call)).
  The test runner calls each test through the driver
  ([Principle 11](principles/11-single-pipeline-mode-parameters.md)); the one
  host site that runs compiled code outside it is macro clauses, by design
  ([process lifecycle §3.5](../intrinsics/process-lifecycle.md#35-potential-extension)).
- **A missing `main` is the batch entry operations' own outcome, not a
  compiler diagnostic** (REPL §5.5, missing-`main` exception; S124-Q8).
  The root-library change is
  S124 packet row D12, approved by the user on
  2026-11-17 and built at `e294852f`.
  - `CompilerSession::trampoline` and `CompilerSession::link_by_name` return a
    root-owned closed sum: the entry file exists and defines no `main`,
    carrying that file's path, or a `CranelispError`. The batch driver matches
    it once and renders the first case as a line naming the file and `main`,
    with an error category and with no position and no span: the exception
    lifts the location only, and REPL §5.1 item 1 still binds. The category
    is the renderer's constant for this one case, not a field of the sum.
    The return type states the refusal, so neither mode can omit it or
    report it through another route.
  - The refusal has one producer and one renderer, both in this context. No
    other context produces, forwards or renders it, and the REPL never
    reaches it (`spec/10-io.md` §10.6.2), so it is not a types-crate value
    ([Principle 15](principles/15-facade-types-live-with-behavior.md)).
  - `CranelispError` and `ErrorLocation` do not change (§7, error locations).
    A refusal about an existing `main` stays a `CranelispError` located at
    that definition.
- **Linked executables carry the parameters effective at `--link`**
  (`repl/spec/00-cli-invocation.md` §0.8). Compile-time switches, such as the
  ownership toggle or a codegen dump, are fixed by compilation; runtime
  switches are fixed by the capture intrinsics produces
  ([§4b](#4b-intrinsics-cratescranelisp-intrinsics) invariant 18).
  Agent settings are read only in the binary's agent module, never by the
  runtime's switch source, so they are never baked, and the exe-bundle does
  not depend on the root crate.
- **The binary's threads keep the host's default stack guard.** The binary
  creates its compile workers and the REPL evaluator. It sets no guard size
  on a thread and runs no language code on a stack it allocated itself.
  Emitted frames probe at a 4 KiB interval (§3 invariant 11), a backend
  constant this context cannot see, so a change that does either returns to
  `arch` first. Asserted, with a named falsifier
  ([safety invariants](safety-invariants.md) R23).
- **The binary sets the stack a compile walk runs on** (S127, defect 1067; not in
  source). The frontend, typecheck and the backend recurse once per nesting level
  of a program. The frontend bounds that nesting (§1 invariant 12); typecheck
  and the backend set no limit of their own. Every thread that runs
  such a walk is spawned with one explicit stack size, a constant of this context,
  in place of the host's default. A stack size is not a guard size and the stack
  is still the host's, so the bullet above holds.
  - The constant is 64 MiB of reserved address space per thread. In the debug
    build it carries a nested application 1,800 deep and a quoted list 600 deep,
    against 49 in `stdlib/`, `examples/` and `exemplar/`
    ([binary concurrency §2.11](../int/concurrency-architecture.md#211-the-stack-a-compile-walk-runs-on-s127-defect-1067-not-in-source)).
    The release build is not measured and the constant does not wait for it:
    defect 1067's cells are its falsifier in whichever profile runs them.
  - The threads are the priority workers, the nice workers and the session's
    evaluating thread, which leaves the process's main thread for a spawned one.
    Rust's runtime gives that thread its alternate signal stack, so the
    exhaustion report of §4b holds; the `s125_stack_exhaustion_*` cells measure
    it.
  - **Language code gains nothing from the constant across modes.** A linked
    executable runs a program on its own main thread, with the host's stack. If
    the moved thread also runs a `--run` program, that program can recurse deeper
    than its linked twin, which is a divergence between modes. `design`(int)
    states which thread runs the program driver and the test child before the
    move is built, and the move returns to `arch` if that thread's stack grows.
  - Each other context keeps its frame per level small and pins it with a module
    test on a thread of a stated size
    ([typecheck inference §6](../typecheck/inference.md#6-stack-depth-s127-defect-1067)).
  - The constant and the compilation nesting limit are one decision (spec
    appendix C §C.7;
    [row NL-1](interfaces.md#the-compilation-nesting-limit-row-nl-1)). The
    limit is the depth the constant carries with measured headroom, so a form
    past it is refused with a located error before a walk exhausts the stack.
    A thread that runs the reader, the expand loop or the AST build on another
    stack is outside that bound.
  - **The binary's two walks before the gate read the frontend's constant**
    (not in source): the expand loop's descent and the conversion of a macro's
    result bound their own recursion with it and hold no second number.
  - **A refused result is released by intrinsics, at any depth.** A macro
    result past the limit is still a runtime value the binary must release.
    The releaser is intrinsics' `consume_sexp` and `consume_slist`, which must
    use stack independent of the value's nesting (built 2026-12-09,
    uncommitted and under review). The binary interprets no tag and walks no field to
    release a value ([Principle 07](principles/07-single-source-of-truth.md)).
- **Every file the compiler writes is replaced atomically.** A panic on one
  thread can end the process while another writes, such as a background
  cache write, as `SIGKILL` already can. Named falsifier: a truncated or
  partial artifact readable after an exit mid-write.
- **A cached object's validity record identifies everything the object was
  derived from.** An importer's object embeds its dependencies' slot indices
  ([symbol-table lifecycle §4.3](symbol-table-lifecycle.md#43-slot-identity)),
  and after an ABI-changing REPL edit followed by a textual revert a
  dependency's slot layout is not a function of its source. The dependency
  record therefore identifies each dependency's published slot layout, not
  only its source text
  ([Principle 7](principles/07-single-source-of-truth.md)). Not in source at
  `4b58ab93`, where the record maps each module to a source hash (ACT-1052).
  The backend's manifest compares opaque strings the binary supplies on both
  sides, so the correction is the binary's and changes no backend surface. It
  changes the meaning of a persisted value, so `CACHE_SCHEMA_VERSION` is
  bumped with it. A typed field on `CachedModuleRef` or `CacheManifest`, or a
  change to `check_manifest`, is a public change that returns to `arch`.
- **A module's role is read from the session, never from the shape of its
  name ([Principle 19](principles/19-no-module-privileged-by-name.md)).** Spec
  §10.9.1 makes a `platform` form outside the entry module a compile-time
  error. The check keys on the session's entry module. At `4b58ab93` the
  binary instead skips the form when the module path contains a dot, which
  treats a root-level non-entry module differently from a nested one
  (ACT-0973).
- **Mutual imports are a cycle error, not a deadlock.** All signatures of a
  module's import closure register, in topological order, before any body
  checks; a cyclic closure has no order and is diagnosed at the import.
  Mutually importing modules are not compiled.
- **The signature barrier is a requeue gate, never a parked pool thread.** A
  worker that reaches an unready closure registers the missing members, frees
  its thread and is requeued when the closure is ready, so a bounded pool cannot
  deadlock by exhaustion. The REPL thread waits without consuming a pool slot
  and holds its entry module exclusively while driving. Readiness is the
  module's terminal pool state; there is one readiness protocol
  ([design](../int/signature-body-prepass.md)).
- **Bare-name ambiguity hints are cluster-robust by data, not by mode**: the
  same path serves one large batch cluster and per-form REPL clusters.

---

## 7. Cross-crate types — `crates/cranelisp-types/`

**Bounded context.** The single home for everything that crosses crate
boundaries: data that flows by ownership, and marker traits downstream crates
implement to supply concrete types where a boundary is generic. It depends on
nothing in the workspace. The crate is `arch`'s own; consumers route shape
changes to `arch`. [Principle 15](principles/15-facade-types-live-with-behavior.md)
governs membership: crossing one boundary alone does not move a type here.

**Catalog by family.** AST and type expressions; the type representation,
schemes, substitutions and the concrete boundary type; `Sexp` and the
reader-quote classifier; the symbol table, its declarations and lifecycle;
resolution; module aliases; typed resolution and ownership carriers; the
post-monomorphisation codegen view; heap header and value-layout classification;
the sum-type representation; the GOT table; marshal tags; scheduling and concurrency vocabulary; identifier
newtypes; spans, errors and warnings; shared constants. Narrative companion:
[boundary types](interfaces.md).

**Contracts stated here.**

- **Symbol table and lifecycle.** Types owns the per-spelling candidate and
  binding store, the declaration families, callable lifecycle states, slot
  claims and atomic module publication. One authored declaration has one
  canonical `Binding`; imports and re-exports are candidate references that
  carry identity and local visibility, never a copied scheme or lifecycle.
  **Callability is structural:** a callable has a GOT slot only in a concrete state whose scheme is concrete, and
  slots are minted only by the table. Templates, inline primitives and
  host-promised externs have no slot by construction
  ([Principle 20](principles/20-model-invariants-by-representation.md)). The
  compilable projection is `codegen_targets()`; the table is deliberately both
  the checking environment and the codegen manifest, because a second structure
  would be a parallel store. Contract:
  [symbol-table lifecycle](symbol-table-lifecycle.md). Executable identity:
  [uniform executable identity](s122-overload-reorder-publication.md).
  Concreteness: [total concreteness](total-concreteness.md).
- **Plain fields under a table guard are the concurrency end state.** Every
  per-module write is serialized by the session map's guard; the GOT is the one
  genuinely concurrent surface and is atomic per slot. The session collection is
  a map of module path to table; there is no per-symbol concurrent map.
- **Visibility is per exposure; documentation is per declaration.** A
  declaration's visibility lives once on its binding and an exposure's on its
  candidate. Docstrings live on the declaration facet that owns them. A module
  preamble is a table-level field, deliberately off the symbol axis so it cannot
  leak into import or export enumeration.
- **Form records and effects are complementary.** The table's import and export
  lists record what the user wrote, in order, for source regeneration and
  duplicate warnings. Binding and candidate visibility record the effect used by
  resolution. Neither retires the other; parse-time installers keep them
  consistent.
- **Insertion-time conflict enforcement.** Rename collisions within a table and
  mount collisions within one owner's aliases are structural. A mount that
  collides with a loaded module path crosses two tables, so the installer must
  check it atomically.
- **Module aliases are session-level**, keyed by owner and name through the one
  types key function, and looked up by a referring-module-scoped walk
  ([scoped module aliases](module-alias-scoped-lookup.md)). The walk is also
  the one reading of a written module path: `super` is the referring
  module's parent through no alias, and no module in a top-level one. Module path,
  in-module symbol and receiver-pinned type name remain three distinct keying
  domains.
- **Resolution is a types-owned query.** `ResolutionScope` performs the import,
  alias, visibility and chain walk with the prelude fallback fixed at scope
  construction; the caller chooses the first-hop view. The binary's macro
  recognition passes committed tables and typecheck passes staging over live.
  Cross-module hops always land in committed modules
  ([prelude and explicit imports](prelude-import-convergence.md),
  [resolve home before enumeration](resolve-home-enumeration.md)).
- **A pass that needs an identity before typecheck resolves it through this
  query and carries the verdict as structure.** Macro-head recognition does
  so today; the bind-chain pass does so once
  [its callee resolution](../int/bind-chain-analysis.md#31-pattern-recognition)
  lands (not in source at `4b58ab93`).
  [Principle 24](principles/24-resolve-once.md) fixes one derivation stage
  per identity; it does not make typecheck that stage. Such a pass conforms
  on four terms:
  - Its verdict leaves the tree as structure: an expansion, or a `ParBind` or
    `LaunchContinue` node whose consumed callee is removed. No later stage
    resolves that name again.
  - A node the pass leaves in place is resolved by typecheck alone, and the
    pass's answer for it has no effect.
  - The pass adds no resolution rule. It calls this query over the one
    committed-scope construction macro recognition uses. What it knows beyond
    the committed scope, such as lexical binders and the cluster's unpublished
    declarations, may only withhold the rewrite, never grant it
    ([Principle 25](principles/25-narrowing-carries-its-check.md): the
    unrewritten program is the conservative fallback).
  - The residual is a name the committed scope and typecheck's staged view
    resolve differently. A wrong grant there is silent, because the callee is
    gone. The pass's design names each such case with its falsifier, and the
    claim stays asserted until each falsifier runs as a committed test.
- **A reference says where it is read.** `Sexp::Symbol`, `Expr::Var`,
  `SymbolRef`, `TypeRef` and `TraitRef` carry a `ReferenceScope`: the
  enclosing context, or a named module's top level. `Sexp` carries it on
  every symbol because a macro handles a form as data; only a reference
  position reads it. The scope is part of equality and no part of printing
  ([macro expansion ownership §1.1](macro-expansion-ownership.md#11-whose-names-an-expansion-holds)).
- **After typecheck a variable is its verdict.** `MonoExpr::Var` holds a
  `VarRef` and no spelling, so no reader of a monomorphic body can decide
  local or global from a name
  ([safety register R26](safety-invariants.md#4-the-foundational-invariant-register)).
- **The type decides how a sum-type value is held.** Types derives one
  representation case for each sum type from its constructors and one private
  inline policy; every producer and reader in every context asks it, and none
  compares a word with a number of its own
  ([sum-type representation](interfaces.md#sum-type-representation)). The
  policy can be revised without touching a consumer. A consumer that cannot
  obtain a type's case refuses; it does not choose one
  ([Principle 24](principles/24-resolve-once.md)).
- **An error location has no "file, no position" value.** Every
  `CranelispError` carries an `ErrorLocation` whose span is always present;
  `Span::SYNTHETIC` (`0..0`) means the producer had none. REPL §5.5 makes that
  a defect for a compiler-stage diagnostic, and the rendered `0..0` is what
  the solution tests observe to detect it. A location that rendered cleanly
  without a position would let any producer exempt itself and pass those
  guards unlocated. The one refusal the spec exempts is carried outside the
  type (§6, known architectural constraints).
- **An error's presented position is fixed once, against its own text.**
  A span is a byte range of the producer's text. `CranelispError::locate_in`
  records the line, the column and the span in Unicode scalar values together,
  where that text is in hand, and the first text wins. `Display` prints the
  scalar span from then on, so presentation converts nothing and reads no
  file. The binary is the one caller and owes the right text
  ([row EL-2](interfaces.md#an-errors-position-is-fixed-in-its-text-row-el-2)).
- **Trait implementations split by placement.** The discovery shell lives in the
  trait's defining module under a keyed name and points at the writer's module,
  which holds the method bodies and their slots. Importers follow the trait
  reference and probe one key
  ([trait-implementation persistence](trait-impl-cache-carrier.md)).
- **Trait methods are addressed by a composite member key** in the trait's
  defining module. A trait is not a module namespace and `FQSymbol` stays two
  components. Constructor keys follow
  [constructor keys](dotted-ctor-canonical-keys.md).
- **FQTypeName binding — resolved-stage type identity is module-qualified.** Bare type names are
  confined to syntactic-lift sites and receiver-pinned helpers.
- **One structural renderer.** `render_type` is the single type-to-text walk;
  naming conventions are configuration values, and REPL-only decoration stays in
  the binary.
- **Soundness-coupled predicates are single-sourced here.** Value-layout
  eligibility, concreteness, the IO result-root rule and the
  ownership-analysis toggle each have one definition that typecheck and backend
  both delegate to, because two copies could disagree unsoundly. Value-layout
  eligibility has had no backend reader since S124 retired value flattening
  (`441e31ea`) and stays published as a release-tier fact ([heap classification](interfaces.md#heap-classification)).
- **Registration funnels.** ADT registration derives its complete entry set
  through one builder shared by typecheck and the binary's bootstrap. No generic
  "module table from a source" abstraction exists, because no consumer
  dispatches over an unknown source kind.
- **State types expose accessors; data-record DTOs expose fields.**
- **Test support is feature-gated.** `test_support` is compiled only for tests
  or the `test-support` feature, and the production baseline is generated
  without it.
- **Marker traits** (`CodeStore`, `LinkerStore`) keep this crate ignorant of
  backend and runtime concrete state.

**Out of scope.** Anything that would invert the dependency graph (Cranelift,
JIT or linker types, the concrete code carrier); orchestration; runtime
intrinsics; typecheck's per-form transient state.

**What crosses the boundary.** Every public item is a boundary type; the crate
is its surface. Cache serialization rules and runtime-only exceptions are in the
[types memory](../../crates/cranelisp-types/AGENTS.md).
