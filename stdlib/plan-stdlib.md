# Standard library design

`dev` owns this design of the reference standard library, deployed narrowly to
`stdlib/`. It records the principles, the curated surface, the module map, the
self-test model, the unbuilt surface and the open stdlib decisions. Module
source is the authority for exact names and signatures. The
[spec §11](../spec/11-stdlib.md) records what the language guarantees any
library author, and this document does not restate it. The
[stdlib memory](AGENTS.md) carries authoring conventions and the self-test run
recipe. Delivery history is in Git.

Status labels used below:

- **Current:** verified against source.
- **Planned:** end-state design, not built or scheduled.
- **Open:** awaiting a decision or an owner's work.

## 1. Surface

### 1.1 Purpose

- Provide the vocabulary programs are written in: the primitives and special
  forms are the grammar, and the stdlib is the dictionary.
- Establish the trait bedrock (`Eq`, `Ord`, `Num`, `Display`) and the core data
  structures.
- Serve as model code: idiomatic stdlib source teaches how Cranelisp should be
  written.

### 1.2 Principles

- **Final form only.** Write each module in its end-state form, and add it only
  when the language supports it. Do not ship an interim or throwaway version.
  [No interim implementations](../design/arch/principles/08-no-interim-implementations.md)
  applies.
- **Modular.** A module carries at most about 100 lines of public API. Shell
  modules (`compare.cl`, `num.cl`, …) only declare submodules.
- **Depth signals generality** (§3.1).
- **Small, optional prelude.** Nothing in the prelude is required for the
  language to work, and an empty prelude is valid (root
  [design principles](../AGENTS.md#design-principles)).
- **Self-testing.** Every definition-bearing module ships backing self-tests (§2).
- **Clojure-aligned vocabulary.** Unify `List`/`Vec`/`Seq` later through
  collection traits. In the interim, do not bind one concrete family to a
  shared bare name (§1.5).
- **Separation.** `tests/` and `examples/` never depend on the stdlib (root
  [design principles](../AGENTS.md#design-principles)).

### 1.3 Naming

- Use kebab-case, a `?` suffix for predicates and a `!` suffix for effect
  sugar (`bind!`). Types and traits use PascalCase.
- Until a collection trait owns the shared verb, concrete families keep
  disambiguated names: `vec-map`, `map-list`, `seq-map`.
- Deliberate departures from Clojure:

| Cranelisp | Clojure | Reason |
|---|---|---|
| `show` | single-argument `str` | `Display` trait method |
| `fmap` (planned) | none | Functor method |
| `range-from` / `range` | `range` | `seq.lazy/range-from` is infinite; `collections.vec/range` is a finite half-open Vec |
| `pure`, `bind!` | none | IO model |
| `derive` | none | Generated trait implementations |
| `const` / `def` | `def` | Inline substitution versus a zero-argument function |
| `assert-eq` | `(is (= …))` | Returns `(Option String)` rather than raising |
| `/` on `Float` only; `num.int/quot` | `/` on integers returns a ratio | `/` is `Fractional`, implemented for `Float` alone; integer division is `quot`, returning `(Option Int)` (§3.3 Division; user ruling 2026-12-03) |

### 1.4 Prelude

**Current.**

- `prelude.cl` is a pure re-export shell. Its `(export …)` forms are the
  authoritative prelude-bound set, so read that set from source rather than
  from a copy.
- The prelude exports:
  - the trait operators and `show`;
  - `str`;
  - `Option`, `Result` and `List` with their constructors, plus `empty?`;
  - the `list` and `vec` construction macros;
  - threading, control, definition and IO-monad macros, plus the
    `primitives/pure` lift;
  - the four scalar types `Int Bool Float String`, which bare type annotations
    need (spec §3.1).
- Everything else is reached by explicit import.

**Decision (S113), not exported:** `Default`/`default`. Import the method alone
(`(import [default [default]])`), which suffices for dispatch under spec §7.11.2.
The reasons:

- `default` is rare.
- It dispatches only with a `:Type` annotation, so promotion saves no call-site
  annotation.
- Bare `default` is a common word that downstream code would have to avoid.
- The other non-operator traits are module-qualified.

The user may revisit this boundary. Promotion is a one-line `(export …)`.

**Planned additions, not made:** `derive` (see §3.3 derive), `min`/`max` and
`inc`/`dec` (not built; §4.1). Keep the prelude to roughly 30–40 names.

### 1.5 Managed surface

**Current.**

- Users write the curated vocabulary (`+`, `=`, `<`, `show`, `str`, `count`)
  rather than raw primitive names (`add-i64`, `vec-get`). The prelude
  re-exports no primitive function that has a curated name. `pure` is the
  language's lift (spec §10.2) and has no curated alternative, so the prelude
  re-exports `primitives/pure`.
- Curation governs only which names are bare. It must not change reachability.
  Three invariants follow from spec §3.1, §8.8.1, §8.9.1 and §8.11.4:
  1. `primitives/<name>` stays reachable regardless of imports and prelude
     content.
  2. An empty prelude stays valid.
  3. Nothing curated is the only route to a capability.

| Tier | Contents | Reached by |
|---|---|---|
| Bare prelude | §1.4 | No import |
| Curated, module-qualified | Collection verbs, `vec-*` / `*-list` / `seq-*` families, string and number helpers | `(import [module [name]])` or `module/name` |
| Raw primitives | `add-i64`, `vec-get`, `str-concat`, … | `(import [primitives [name]])` or `primitives/name` |

- **Reserved verbs.** `collections.vec` curates `count`, `get`, `conj` and
  `assoc`. They and `map`/`filter`/`reduce` stay out of the prelude until a
  collection trait owns the bare name
  ([spec §11.4a](../spec/11-stdlib.md#114a-curated-collection-verb-naming-reservation-non-normative)).
  List `first`/`rest` and pair `first`/`second` are also module-qualified.
  §11.4a.1 permits re-exporting both `first` accessors, but that curation
  choice has not been made.
- **Downstream names.** A downstream definition whose scheme overlaps a
  prelude-bound declaration of the same spelling is refused at registration,
  even when unused or only used qualified
  ([spec §8.6.4](../spec/08-modules.md#864-module-scope-candidate-registration)).
  A non-overlapping definition stays a candidate, and its unqualified use is
  selected by type or reported ambiguous (§8.6.5). Teaching surfaces should
  choose names outside the prelude-bound set.

## 2. Self-tests

**Current.**

- Each self-test module is a separate backing file at
  `<module-dir>/<stem>/test.cl`, module `<module>.test`. The parent declares
  `(mod- test)`.
- Tests are `test-*` functions of type `(Fn [] (Option String))` that use
  `testing.assertions`.
- `test-runner` runs what `discover-tests` finds. The memory gives the
  recipe, and eligibility is in
  [the in-language runner](../design/arch/test-discovery.md#43-the-in-language-runner-over-discovered-pairs).
- Self-tests are stdlib-internal evidence. Solution-level evidence lives in
  `tests/stdlib_conformance.rs`, owned by `test`:
  - the eight `stdlib_public_modules_compile_and_run_*` cells partition the
    public modules between them and together compile and run every one;
  - the `stdlib_core_io_*` and `stdlib_timeout_*` cases exercise `core.io`.
- Coverage: 27 of the 38 non-prelude modules carry self-tests. Nine more are
  shells that need none. Two definition-bearing modules have no self-tests:
  `core.io` (below) and `derive.helpers` (exercised only through
  `derive.test`). See §6.2.
- A discovered test is `(Fn [] (Option String))`, so it cannot run an IO
  action. `core.io` therefore has no self-tests: every combinator returns an
  IO action. Its evidence is the `stdlib_core_io_*` and `stdlib_timeout_*`
  cells, which run `>>`, `map-io`, `when-io`, `unless-io`, `sequence-io` and
  `timeout` in every mode; `race` is exercised through `timeout`.
  `io/monad/test.cl` covers only the forms that expand without `bind`.
- One test header lists withheld cases: `io/monad/test.cl`.

## 3. Modules

### 3.1 Depth principle

| Depth | Character | Example |
|---|---|---|
| 1 | Standalone, small, universal | `control`, `default` |
| 2 | Foundational, grouped by domain | `compare.eq`, `fn.option` |
| 3+ | Specialised within a domain | `derive.helpers` |

### 3.2 Module map

**Current.** Each module's responsibility is listed below. `(t)` marks a
backing self-test module.

```
stdlib/
├── prelude.cl              re-export shell (§1.4)
├── control.cl (t)          when, unless, cond, case
├── defs.cl (t)             const, const-, def, def-
├── default.cl (t)          Default trait + scalar and Option impls
├── derive.cl (t)           derive dispatch + derive-Eq/-Ord/-Display macros
│   └── helpers.cl          Sexp construction helpers for derive
├── test-runner.cl (t)      discovery runner, Outcome/Tally reporting (REPL only)
├── compare/  eq.cl (t)     Eq trait + scalar, Option/Pair impls
│             ord.cl (t)    Ord trait + Int/Float/Bool, Option/Pair impls
├── num/      num.cl (t)    Num (+ - *) for Int/Float; Fractional (/) for Float
│             int.cl (t)    Int helpers, including quot and rem
│             float.cl (t)  Float helpers
│             bits.cl (t)   64-bit bitwise layer over native primitives
├── text/     display.cl (t) Display trait + scalar, Option/Pair impls
│             string.cl (t) str macro + string helpers
├── fn/       option.cl (t) re-exports primitives Option/Some/None
│             result.cl (t) Result type + Eq/Ord/Display, combinators
│             compose.cl (t) identity, compose, pipe, flip
│             threading.cl (t) ->, ->>
├── collections/ list.cl (t)     List type + Eq/Ord/Display, list macro, list operations
│                vec.cl (t)      vec macro, curated verbs, vec-* family, range
│                pair.cl (t)     re-exports primitives Pair + accessors
│                either.cl (t)   Either type + Eq/Ord/Display, operations
│                parallel.cl (t) par-map, par-reduce, par-map-reduce
├── seq/      lazy.cl (t)   lazy Seq with producers and consumers
├── io/       monad.cl (t)  do, bind!
├── core/     syntax.cl (t) SList and reader-annotation helpers for macro authors
│             io.cl         IO combinators: >>, map-io, race, timeout, when-io, unless-io, sequence-io
│             tracing.cl (t) Trace re-exports + display (spec §11.5)
└── testing/  assertions.cl (t) assert-eq, assert-true, assert-false, check
```

The depth-1 shells `collections.cl`, `compare.cl`, `core.cl`, `fn.cl`, `io.cl`,
`num.cl`, `seq.cl`, `testing.cl` and `text.cl` declare their submodules.

### 3.3 Module notes

**Current.** This section records non-obvious decisions only; source docstrings
carry the rest.

- **Traits.** The stdlib declares `Eq`, `Ord`, `Num`, `Fractional`, `Display` and `Default`,
  with impls for the scalar primitives. `Eq`, `Ord` and `Display` are also
  implemented for `Option`, `Result`, `Pair`, `List` and `Either`, each
  constrained on its type arguments, and `Default` for `Option` (`None`).
  User ADTs obtain impls through `derive` or by hand.
  - *Placement.* An impl for a `primitives`-seeded type lives in the trait's
    module, so it is present wherever the trait is reachable. An impl for a
    stdlib-defined type lives in the type's module.
  - *Semantics follow `derive`.* Equal means the same constructor with equal
    payloads. Order is constructor declaration order (`None` < `Some`,
    `Ok` < `Err`, `Nil` < `Cons`, `Left` < `Right`), then the payloads
    lexicographically; only `<` is structural, so `Ord` needs no `Eq`.
    `show` gives `Some(1)`, `Err(bad)`, `Pair(1 a)`, as `derive-Display`
    would; a `List` shows in Clojure list form, `(1 2 3)`.
- **One canonical seeded type.** `fn.option` and `collections.pair`
  re-export the `primitives`-seeded `Option` and `Pair` rather than defining
  second types. Because the source is the same,
  duplicate imports deduplicate (spec §8.6.4).
- **One `pure`.** The prelude re-exports the `primitives/pure` lift; `io.monad`
  defines only `do` and `bind!`. A second library `pure` would make the bare
  name ambiguous for a program that also imports `primitives/pure`. `IO` has
  no constructors (spec §10.1), so library code lifts with `pure`.
- **`Ord String` is deliberately absent.** Lexicographic order compares
  Unicode scalar values (spec §3.1), no primitive orders them, and a
  substring-based order would be silently wrong. `Eq String` exists. See §6.3.
- **Division.** `/` belongs to `Fractional`, not `Num`, and only `Float`
  implements it (IEEE 754, total). `Int` has no `/`: integer division fails
  for a zero divisor and for `Int.MIN / -1`, a `self`-typed method cannot
  report that, and mapping the failure to a value would hide it from callers
  that need it ([spec §7.7.1](../spec/07-traits.md#771-num),
  [§12.7.3](../spec/12-runtime.md#1273-arithmetic-policy)). Integer division is
  `num.int/quot`, Clojure's name, returning the primitive's `(Option Int)`.
  `num.int/rem` returns `(Option Int)`, `None` only for a zero divisor;
  `Int.MIN rem -1` is `Some 0`, as Cranelift's `srem` defines it.
- **Vec access.** `collections.vec/get` and `assoc` keep the primitives'
  `Option` results. The `vec-*` loops end on `vec-get`'s `None`, which marks
  the end of the walk.
- **`num.bits`** applies full 64-bit two's-complement semantics over the native
  bitwise primitives (spec appendix A §A.3). `bit-shift-right` is arithmetic,
  and no unsigned shift exists.
- **`text.string`.** Lengths, indices and widths count Unicode scalar values,
  as the primitives do ([spec §3.1](../spec/03-types.md#31-primitive-types)).
  `index-of` keeps its `-1` not-found result as its own contract and is linear
  (one `split`); `reverse-str` reverses the `split ""` scalars. The public names `char-to-digit`/`digit-to-char` keep the
  `-to-` spelling. Names containing `->` now parse, but renaming would break
  callers. `str-assoc` is the Clojure-aligned alias of `replace-at`.
- **`collections.vec/range`** is half-open `[lo, hi)` and empty when `hi <= lo`.
- **`collections.parallel`.** The `par-*` functions are ordinary library
  functions. They split half-open index ranges over two independent `let`
  bindings and rely on inferred lenient evaluation
  ([lenient evaluation](../design/backend/lenient-eval.md);
  [effect concurrency](../design/arch/effect-concurrency.md) §7). Inside a
  `trace` evaluation is strict for its whole dynamic extent
  ([spec §4.12.2](../spec/04-expressions.md#4122-semantics) item 2), so the
  `par-*` functions run sequentially there with unchanged results.
- **`core.syntax`** supplies SList helpers plus explicit-import reader-annotation
  helpers: `annotated?`, `annotation` (returns `(Option Sexp)`) and
  `unannotate`. They are macro-authoring tools, not prelude exports. The
  node contract is in the
  [annotated S-expression architecture](../design/arch/annotated-sexp-node.md).
  `~@` expands to `macros/sconcat`, which the compiler seeds
  (`crates/cranelisp-frontend/src/quasiquote.rs`), so the stdlib does not
  provide it.
- **`derive`.** `derive-Eq`/`-Ord`/`-Display` take a `deftype` form for
  introspection but do not define the type, so the type must already exist.
  The macros cannot be tested inside `derive.cl`'s own submodule, because a
  macro is available only to later forms in its module (spec §9.3.4). The
  consumer module `derive/test.cl` is therefore the test home. The dispatch
  form `derive` emits the `deftype` and its impls in one `begin`;
  `derive.test` exercises it.
- **`testing` and `test-runner`.** `test-runner` references
  `discover-tests`, so it loads only in the REPL. It is a root module, not a
  `testing` child, so a batch program importing `testing` never compiles it.
  Use it from a REPL session in a
  root module the entry never imports. Anything a batch program needs,
  including `check`, lives in `testing.assertions`.
- **`compare`.** `Eq` requires `=` and `Ord` requires `<`; `!=`, `>`, `<=`
  and `>=` are default methods built from them, so an impl, including a
  derived one, defines one method. `Int` and `Float` override the `Ord`
  defaults with native comparisons; `Float` must, because a NaN operand makes
  every comparison false where the default `<=` would be true.
- **`Result` is the library's.** `fn.result` defines it; the compiler seeds
  no `Result` (ACT-1117), so a value renders as `fn.result/Result`.
- **`core.io`.** `race` is `(select [a b])` (ACT-1112): tie order, a faulting
  branch and the loser's cancellation are the `select` node's
  ([S130 evidence delta §5.1](../tests/plan/s130-evidence-delta.md#51-act-1112-race-against-a-two-branch-select)).
  `timeout` composes `race` with the `sleep` leaf, so a timeout cancels the
  losing arm (spec §10.12.8–§10.12.9).
- **Accessors.** A deftype-level field list mints accessors. A constructor-arm
  payload does not, so `List`, `Seq`, `Either` and `Outcome` are destructured
  with `match`, with field verbs written by hand (memory §Current authoring
  constraint).

## 4. Unbuilt surface

### 4.1 Planned modules and operations

**Planned.** This is the end-state design. None of it is built or scheduled.

| Home | Planned surface |
|---|---|
| `compare.hash` | `Hash` trait + scalar impls; prerequisite for Map/Set |
| `compare.ord` | generic `min`, `max`, `clamp` over `Ord` (today `num.int`/`num.float` carry type-specific versions) |
| `num.num` | `inc`, `dec` |
| `num.int` | `zero?`, `pos?`, `neg?` |
| `num.float` | `floor`, `ceil`, `round`, `sqrt`, `nan?`, `inf?` (may need primitives) |
| `num.unchecked` | `Unchecked` wrapping-arithmetic trait; never in the prelude |
| `text.string` | curated surface for the string primitives (`split`, `join`, `replace`, `trim`, `substring`, `to-upper`, …), which are reached from `primitives` today |
| `text.format` | number formatting with precision (`pad-left`/`pad-right` exist in `text.string`) |
| `fn.option` | `is-some?`, `is-none?`, `unwrap-or`, `and-then`, `and?`, `or?`, and a mapping operation (name subject to §1.5) |
| `fn.result` | `or-else` |
| `fn.compose` | a constant-function combinator; the name `const` is taken by the `defs` macro |
| `fn.combinators` | `partial`, `juxt`, `complement`, `memoize` |
| `fn.threading` | `as->` |
| `control` | variadic `and`/`or`; decided to live here as short-circuiting control macros |
| `collections.functor`, `collections.foldable` | `Functor` (`fmap`) and `Foldable` (`fold`) traits, with impls in each type's module; the trait-dispatched owner of the §1.5 reserved verbs |
| `collections.map`, `collections.set` | hash-based `Map`/`Set`. The implementation strategy is undecided (HAMT, balanced tree or sorted Vec) |
| `collections.vec` | `fold-right`, `find`, `take`, `drop`, `zip`, `enumerate`, `nth`, `contains?`, predicate count, `flat-map`, `distinct`, `index-of`, `sort`, `sort-by`, `min`, `max` |
| `testing.assertions` | shorter aliases `assert=`, `assert`, `assert-some`, `assert-ok`, only as thin aliases |
| prelude | `derive`, `min`/`max`, `inc`/`dec` once built (§1.4) |

### 4.2 Requested functions

This is the groomed backlog of requested library functions. A request is a
function or namespace that can be written in Cranelisp from existing
primitives and special forms. Other findings go elsewhere:

- a defect goes to a failing test;
- a needed primitive or language change goes to an action;
- per root [usability findings and defects](../AGENTS.md#usability-findings-and-defects).

Flow:

1. `sprint` batches requests surfaced by other roles.
2. `dev` on `stdlib/` records each one with its Clojure analog and a priority:
   - P1: repeated friction;
   - P2: surfaced once and useful;
   - P3: completeness.
3. `sprint` pulls high-priority rows into an increment.
4. A row leaves this table when the function lands with self-tests.

| Function | Clojure analog | Surfaced by | Priority | Status |
|---|---|---|---|---|
| `vec-slice` | `(subvec v start end)` | Vec availability review (S3): take-then-drop traverses twice | P3 | requested |
| `vec-pop` | `(pop v)` | Vec availability review (S3): stack-like use | P3 | requested |

## 5. Future byte-backed text

**Planned, blocked on user rulings.**

- Cranelisp has native `String`. It has no `Byte`, no `(Vec Byte)` text, no
  `Utf8Literal` and no stdlib `int-to-string`.
- The [byte-backed text exploration](../design/arch/byte-backed-text.md) owns
  the recommended direction:
  - §12: the negative-accumulator `int-to-string` algorithm, correct at
    `INT_MIN`;
  - §13: the stdlib text verification matrix;
  - §16: the unresolved questions and the gate order.
- No stdlib implementation begins before that gate order is satisfied.
- Native `String` and its primitives stay live until a separately approved
  parity and migration.

The prospective module split has provisional names, pending user naming:

| Module | Responsibility |
|---|---|
| `text.bytes` | byte-vector construction, slicing, comparison, explicit byte indexing |
| `text.utf8` | validation and checked conversion between `(Vec Byte)` and validated text |
| `text.code-point` | scalar decoding/encoding and code-point iteration |
| `text.grapheme` | grapheme segmentation and traversal |
| `text.normalize` | explicit normalization transforms |
| `text.encoding` | approved alternate encodings (UTF-16/32) |
| `text.format` | value formatting, including stdlib `int-to-string` |

Rules for that design:

- Every index names its unit (byte, code point or grapheme). Plain ambiguous
  indexing is forbidden.
- A text carrier must have a field shape determined by its concrete
  parameters.
- Embedding a heap value takes one count per stored node
  ([structural embedding ownership](../design/runtime/s118-structural-embedding-ownership.md)).

## 6. Open decisions and obligations

### 6.1 Function-valued `def` (FIXME 0800 face 3) — user decision

**Open.** `def` is a stdlib macro, not a core form (spec §5.7). `(def k v)`
expands to a zero-argument `k-def` function and a zero-argument macro `k` that
expands to `(k-def)`. Bare `k` therefore yields the stored value, but `(k 1 2)`
fails with the macro's zero-argument clause even when the value is a closure.

- **A — value-only.** Keep the current expansion. A stored closure is called
  after a local binding, `(let [f k] (f 1 2))`. Direct application should get a
  deliberate value-only diagnostic instead of the macro-arity error.
  Compatibility is highest, and the ergonomic gap remains.
- **B — forwarding `def`.** Add a variadic clause so `(k a b)` expands to
  `((k-def) a b)`. Direct calls and currying work, and a non-function reaches
  the ordinary type error. The forwarding must not capture names or reorder
  argument evaluation.
- **C — separate callable binding macro.** `def` stays value-only, and a new
  macro forwards applications. Intent is explicit, but the vocabulary is
  duplicated. Its name must be checked against §1.5 and the §11.4a reservation.

Whichever option is selected must:

- stay a stdlib macro;
- not change how often the stored expression is evaluated relative to current
  `def`;
- specify closure, currying and non-function diagnostics;
- ship self-tests;
- produce a narrow failing `test` reproduction if the compiler fails the
  chosen contract.

The user deferred the choice on 2026-11-27. FIXME 0800 carries it.

### 6.2 Self-test gaps

**Open.** `derive.helpers` is covered only through `derive.test`. `core.io`'s
evidence is the conformance cells (§2).

### 6.3 `Ord String`

**Open.** It needs a primitive that orders strings by Unicode scalar value, or
one that exposes a scalar's code point (§3.3). [ACT-1120](../sprints/actions/ACT-1120-scalar-ordering-primitive-for-ord-string.md)
asks `spec` for the user's ruling on that primitive.
