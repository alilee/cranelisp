# Binding scope — binder identity in the backend

> **Status**: Live. The S121 binder-slot repair is delivered. Ownership is keyed
> by the [uniform counting](uniform-counting.md) plan's binder identity, which
> the emitter maps to a slot here; verified against source on 2026-11-15.
> [Which references are local](#which-references-are-local-rows-mh-1-mh-1b) is in
> source, with the binder slot's type; both verified on 2026-12-16.
> **Owner**: `design` (cranelisp-backend). **Surface**: backend interior only.
> **Authority**: `spec/04-expressions.md` §4.3 (sequential visibility,
> repeated names, shadowing), and `spec/12-runtime.md` §12.3.1 and §12.4.3
> (release of unreachable heap values and lenient-binding independence).

## Purpose and invariant

The backend identifies a binder by its slot, never by its spelling. A name is a
lexical-resolution query, not the key for a binder's value, type or release
obligation. Consequently, leaving a scope removes only that frame's slots, and
same-name binders in a binding vector keep separate obligations: the plan gives
each its own binder identity.

This is an interior correction only: it changes neither language semantics nor
any public facade, persisted schema, or cross-crate edge.

## Binding environment

`ScopeChain` is a stack of ordered frames. Each `BinderSlot` owns one binder's
Cranelift `Variable`, type, and name for resolution. The type is a
`ConcreteType` for every slot and capture
([release contract](non-concrete-release-contract.md) §7.4 step 2). The latest
matching slot in the innermost applicable frame denotes a name. Leaving a scope
pops its frame and releases nothing; every binder was already dropped where it
died.

`CaptureEnv` is distinct from the chain. It is seeded once for an inner
compiler and is owned by the closure environment's drop glue, rather than by a
body frame. Resolution consults a live local slot before a capture, so a local
shadow does not overwrite its capture, and a use of a capture duplicates.

`bind_local` publishes a local's value and type together after its
initializer has compiled. A repeated binder's initializer therefore observes
the preceding binder's complete facts. `fresh_variable` is private and its only
construction paths are `bind_local` and `bind_capture`; slots consequently get
their `Variable` through that single mint boundary.

Per-binding-vector lenient state is positional. Spark admission and dependency
lookup ask which binder is denoted before a position, so a later rebinding
displaces an earlier spark record instead of colliding by name.

The obsolete per-binding closure-glue fields are absent: canonical,
type-directed release has no per-binding glue identifier to retain.

## Which references are local (rows MH-1, MH-1b)

A variable is what typecheck's verdict says it is. A `MonoExpr::Var` carries
no spelling ([row MH-1b](../arch/interfaces.md#a-resolved-variable-has-no-second-name-row-mh-1b)).
Its `resolution: VarRef` is the only key:

- `VarRef::Local { binder, .. }` is the one reference that consults the
  binding environment. It is looked up by `binder`.
- `VarRef::Global(fq)` never consults the binding environment. Every keyed
  read, and every judgment that needs the callee's identity, takes `fq`.

**Why.** Under
[row MH-1](../arch/interfaces.md#a-macro-templates-references-row-mh-1), a
macro template's reference reaches the backend as a `Global` written with
its bare spelling, and a caller's binder with that spelling can be live where
the expansion sits. In `(let [seven 3] (mk))`, where `mk` expands to
`(seven)` and `seven` is the defining module's function, a reader that
matched the spelling against live binders would plan the call as a use of the
caller's `seven` and call an `Int` as a closure.

**What the verdict records.** Typecheck records `VarRef::Local` for every
local reference. It records `VarRef::Global` only for a table hit, and for the
enclosing function's genuine recursion self-reference, which is not a backend
local (`record_reference_target` in `cranelisp-typecheck`'s `checker.rs`).

**The readers.** The compiler, not this list, is the census: a reader cannot
take a field that does not exist.

| Reader | What it decides | Keyed by |
|---|---|---|
| Ownership plan's walk (`ownership_plan`) | Which binder a use consumes, or whether it is a capture | `binder` |
| `callee_is_evaluated` (`ownership_plan`) | Whether an application evaluates a variable callee as a value | `Local`, true; `Global`, false |
| Free-variable analysis (`control_flow::free_vars`) | Closure captures, `par` and dependent-spark dependencies, spark admission and the plan's capture names | `binder`; a `Global` is never free |
| Expression compilation and `counted_type` (`fn_compiler`) | A planned occurrence's value, and a capture's recorded type | `binder` |
| Callable gate (`compile_apply`) | Whether the callee's carrier is checked as a language callable | `fq` |
| Callee dispatch (`compile_var_apply`) | A closure call on a local, or a keyed call | `Local` or `Global` |
| Spark utilisation (`utilization`'s `classify_spark_callee`) | The callee's identity for recursive-SCC membership | `fq`; a `Local` callee is declined |
| Spark worth (`sparkability`'s `is_worth_sparking`) | Whether a callee is a cheap builtin or a constructor | `fq`'s symbol; a `Local` callee is a closure call |

The last two only affect scheduling, and a misclassification there is sound
([lenient evaluation](lenient-eval.md) §2.8.2). `is_self_call` and the
auto-curry classifier also read the verdict. A builtin's lowering keys on
typecheck's `ResolvedCall::BuiltinFn` name, which is a verdict, not the
variable's spelling.

**Diagnostics.** The messages that print a variable are internal invariant
or keying errors. They name the `binder` for a `Local` and the `fq` for a
`Global`.

**A value wrapper's name.** A named function used as a value gets a local
wrapper function (`compile_fn_as_value` in `control_flow/fn_as_value.rs`).
The wrapper's linker symbol is composed from the target's `fq`, the
enclosing function's discriminator and the use's span.

- **The name takes the whole `fq`: module and symbol.** The target part is
  then a function of the verdict, so two value uses of different targets
  cannot share a name. The symbol alone is not enough: `a/f` and `b/f` used
  as values at one discriminator and span would share a name. Nor is the
  written spelling, because two bare `f`s can name different targets. The
  same span arises for two nodes when a span is synthetic or an expansion
  reuses one. A shared name makes the second definition fail loudly as a
  duplicate, so the failure is a refusal, not wrong code.
- **Within a compilation** the name is injective over (target, enclosing
  function and arm, span). Two uses of the same target at the same
  discriminator and span still share a name, and fail as a duplicate
  definition.
- **Across objects and cached objects** the name is not read. The wrapper is
  declared with local linkage, so its symbol is not exported, and no other
  object, cache record or GOT entry names it. The only reader of the text is
  the guard that keeps the local marker off non-local declarations
  (`compiler/resolution.rs`).

**Grade.** **Structural.** No reader can match a spelling, because there
is none. A `Global` has no binder to look up.

**What the backend builds.** No production code in this crate builds an
`Expr::Var`, a `MonoExpr::Var`, a `SymbolRef`, a `TypeRef`, a `TraitRef` or a
`Sexp::Symbol`. Every construction is in `#[cfg(test)]` code: unit-test
modules, inline test modules and `test_support`. A source-level construction
names `ReferenceScope::Enclosing`, either directly or through
`Expr::var(name, span)`, which means `Enclosing`. No fixture needs `Module`.
The backend reads no `ReferenceScope`.

**Cache.** The monomorphic view is persisted, so its shape is under
`CACHE_SCHEMA_VERSION` ([module caching](module-caching.md) §14.2). A wrapper's
name is not: nothing outside its object reads it.

**Evidence.** Rows L1 to L5 are in `compiler/local_reference_tests.rs`. Each
builds its body from an `Expr` through the test harness, which gives a
`VarRef::Global` to any `Var` whose span it has a target for. Each has a
control: the same body with the reference as `VarRef::Local`. The last column
states the wrong answer a reader that matches spellings gives, which is what
the row detects.

| Row | Setup | Expected | A spelling-keyed reader fails it because |
|---|---|---|---|
| L1 | `(let [s "hi"] <s>)`, where the body's `s` has a `Global` target to a function | The plan records no occurrence of the `let` binder for the body, and the binder is released once at its death | The plan binds the body's `s` to the binder |
| L2 | `(let [seven 3] (<seven>))`, where the callee has a `Global` target to a function returning `7` | Runs and returns `7` through a keyed call | Dispatch reads `seven` as a local closure |
| L3 | `(let [s "hi"] (fn [_] <s>))`, where the body's `s` has a `Global` target | The closure captures nothing | Free-variable analysis captures the binder |
| L4 | A body holding a `Global` reference and a `Local` one with different spellings, through free-variable analysis | Yields only the `Local` binder | Yields both |
| L5 | Spark utilisation over a callee whose spelling differs from its `Global` target's symbol, the target being in another module's recursive SCC | Membership is true | Membership is read from the current module and the spelling |

Two rows observe the wrapper's name, in
`compiler/control_flow/fn_as_value/wrapper_name_tests.rs`. Each compiles, then
reads the declared name of every local `wrap` function. The golden CLIF lane
cannot observe it, because it prints callee references as numeric ids.

| Row | Setup | Expected | A name from the symbol alone fails it because |
|---|---|---|---|
| W1 | One function holding value uses of `a/f` and `b/f`, two targets with the same symbol, both at `Span::SYNTHETIC` | Compiles; two distinct wrapper names; calling each closure answers its own target | The two wrappers share a name and the second definition is refused |
| W2 | Value uses of one target written two ways (`f` and `m/f`) at two spans | The two wrapper names carry the same target part, the whole `fq`, and differ only in span | The target part lacks the module |

W1's control is the same function with the two uses at different spans, which
compiles under either composition. W1 compiles `a/f` and `b/f` as targets in
separate JITs, because a target's own label carries no module. Production
never puts two modules into one JIT
([compile to module](compile-to-module.md#71-a-label-is-unique-within-one-modules-compile-not-across-modules) §7.1).

A cell that models a shadowing local leaves the callee's target unset, so the
reference is `Local` (`tco_self_call_carrier_tests`). A cell that gives a
`Global` target to a bound name and expects the local is wrong: the verdict
decides.

## State and assurance

| Property | Grade and evidence |
|---|---|
| A frame pop cannot delete an outer binder's facts | **Structural**: a frame owns its ordered slots and pop removes that frame only. The `ScopeChain` matrix is armed against the former delete-by-name pop. |
| Same-name binders keep separate release obligations | **Structural**: the plan introduces one binder identity per binding, and a drop names that identity, not a name. |
| Fresh `Variable` construction enters through bind sites | **Structural**: the allocator is private; `bind_local` and `bind_capture` are its only construction paths. |
| A repeated initializer observes the preceding bind's type | **Measured (M2)**: the module seam compares the repeated-name program with its one-name rename control and a scalar negative cell. Its recorded post-implementation fault plant fired but is not re-executable without adding a production seam. |
| Positional lenient state displaces an earlier rebinding | **Structural**: admission state is indexed by binding position and queried through the before-position resolver. |
| Par continuation capture of a consuming heap value | **Measured**: `tests/par_cont_capture_consuming_use.rs` permanently guards the accepted codegen change in both `--run` and `--link`; its old-RED/new-GREEN and controls prove the retained capture reference. |
| A displaced same-name heap binder is released before a tail jump | **Measured** end to end: `tail_transfer_releases_the_displaced_same_name_binder_run_and_link` in both `--run` and `--link`. Its module witness was deleted with the tail flushes; the plan's own cells carry the unit tier. |

The six full compared frames and truncated lane windows are bounded evidence,
not a universal non-shadowing CLIF-identity claim. Par captures are an intended
codegen change, so their CLIF need not match a pre-capture baseline.

## Out of scope

No public-API decision is implied, and no cache-schema step of this
document's own. Counting policy is
[uniform counting](uniform-counting.md)'s; release discharge is the canonical
drop-glue registry's.

## References

- `design/backend/backend.md` §8 — backend design index.
- `design/backend/lenient-eval.md` — spark admission and dependent emission.
- `design/backend/uniform-counting.md` — the ownership plan that keys counting
  on binder identity.
- `design/backend/transitive-drop-glue.md` — type-directed release.
- `crates/cranelisp-backend/AGENTS.md` — as-built backend seam guidance.
