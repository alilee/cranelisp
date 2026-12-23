# Execution tracing — `(trace …)`

**Owner** `arch`. This document is the architecture authority for tracing:
what each crate contributes and what crosses between them. Interiors are
[trace codegen](../backend/trace-codegen.md) (backend),
[trace runtime](../intrinsics/trace-runtime.md) (intrinsics) and
[int §7.6.4](../int/int.md#764-reference-edges-and-the-covered-trace-set-row-b10)
(the binary).

**Normative surface.** [Spec §4.12](../../spec/04-expressions.md#412-trace-expression)
(the form); [§3.2.4](../../spec/03-types.md#324-trace-type) (the `Trace` ADT);
[§2.3.10](../../spec/02-grammar.md#2310-trace----execution-trace) and
[§2.9](../../spec/02-grammar.md#29-reserved-words) (root special form, reserved
word); [§12.9](../../spec/12-runtime.md#129-value-display-format) (value
display).

## The mechanism in one page

`(trace expr)` evaluates `expr` once and returns a `Trace` value: a tree of the
function calls made while it ran, each with its name, displayed arguments,
displayed result and elapsed time. The program owns the value and hands it to
ordinary functions that format or inspect it.

- **Calls are indirect.** Every call to a named function loads a code pointer
  from a slot in a per-module table, the GOT, and calls through it.
- **A form swaps tables.** When a form starts it replaces the slots of every
  module it covers with *wrappers*. A wrapper reports the call's entry to the
  runtime, calls the original function, and reports its exit. When the body
  finishes the form puts the original tables back.
- **What is recorded follows the tables.** A call is recorded exactly when the
  slot it loads holds a wrapper. Which tables a form swaps (§5.1) is therefore
  the whole coverage rule. How a call was reached does not matter.
- **The backend emits, intrinsics records.** The backend finds the slots,
  compiles the wrappers and bakes a *display descriptor* for each argument and
  result type (§3). Intrinsics owns the swap, the stack of open calls, the
  rendering and the returned tree (§4). The binary supplies one input, the set
  of modules a form covers, and hosts nothing.
- **One trace at a time.** One thread holds the *trace role* and records. The
  body runs strictly and sequentially on that thread (§7).

The same emitted code serves the REPL, `--run` and `--link` (§2.5).

### Not yet in source

Each item is ruled or approved. The sections named state the target; this
table states where source differs.

| Item | Source today | Authority |
|---|---|---|
| The swap fills the site's `originals` buffer, for a recording form only, and no emitted code writes a buffer (§3.3). A site entered again while it records leaves its recording intact | Every form stores into its site's `originals` and `wrappers` buffers in emitted code before its swap, and the swap takes no `originals`. A re-entered site's wrappers therefore call themselves without end | Spec §4.12.5; [row TR-3](interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3), approved by the user 2026-12-01 |

### Open questions

- **A definition at the REPL prompt and a later turn.** A function defined at
  the prompt holds a form; a later turn loads a new module; a third turn calls
  the function. Source compiles the form in its own turn, so it covers the
  program as of that turn. The specification does not say which program it
  means. Current behaviour stands.
- **A module reached only by a qualified name.** Spec §4.12.3 says "every
  module it imports". This contract covers such a module (§5.1) because the
  whole-program rule needs it and no module is privileged by name
  ([Principle 19](principles/19-no-module-privileged-by-name.md)).

---

## 1. Scope

- This document covers `(trace expr)` only.
- `io_trace` / `IoObserver` (the `CRANELISP_IO_TRACE=1` ring buffer over the
  IO trampoline) is a separate mechanism. It shares no state with `(trace …)`
  and never feeds the `Trace` ADT. Its homes are
  `crates/cranelisp-intrinsics/src/io_observer.rs` and `src/io_trace.rs`.

## 2. Language surface

### 2.1 Form and type

- `trace` is a **root special form**
  ([Principle 10](principles/10-parser-keywords-distinct-syntax.md)). The AST
  builder recognises it in head position before any name lookup. It needs no
  import and has no module path.
- Its name is **reserved**:
  `crates/cranelisp-frontend/src/ast_builder.rs::reject_reserved_binder_name`
  rejects `trace` in every binder and definition position.
- The static type is always `Trace`, whatever the body's type. The body's
  value is not returned; it becomes the root's result string (§3.6).

### 2.2 The `Trace` ADT

- `Trace` is a compiler-seeded `primitives` ADT with one constructor,
  `TraceCall [name params result children nanos]`. `params` and `children`
  are `macros/SList`, so a program walks a trace by ordinary pattern matching.
- `params` and `result` are `String`s formatted when the call was captured
  (§3.4), never lazily from the raw values.
- The form needs no import. The ADT names (`Trace`, `TraceCall`, the five
  field accessors) are `primitives` entries and need an import or a qualified
  name, as `Sexp` does in `macros` (spec §3.2.4).

### 2.3 Why a value

**The form exists to hand its data to library functions that format and
present it** (user ruling, 2026-11-30). `stdlib/core/tracing.cl` is such a
library: it re-exports the ADT names and adds `trace-show-tree`, `trace-show`
and `trace-call-string`, ordinary functions over `Trace`. None of it is in the
prelude.

- A print-only command would stop at the session boundary; a value can be
  bound, walked, summed, filtered and stored. Do not re-shape tracing as
  output.
- **There is no delegated tracing.** A user's own form produces the trace and
  a library accepts the value. A form written in a library takes the ordinary
  coverage rule (§5.1) and serves that library's own tests.
- The compiler's test runner compiles no form and traces nothing
  ([test runner](../int/test-runner.md)).

### 2.4 What is traced

Spec §4.12.3 is the normative list. Within the tables a form swaps (§5.1),
every named function that claims a GOT slot is wrapped, whichever module
defines it. Four kinds of callable have no slot of their own and are never
recorded:

- inline primitives, which compile to instructions;
- host-promised externs and intrinsic-backed `primitives` entries;
- anonymous lambdas, whose effects appear inside the enclosing recorded call;
- overloaded and constrained-polymorphic base names, which are dispatch
  placeholders. Their variants and specialisations have slots and are
  recorded.

### 2.5 Build modes

A form behaves identically in the REPL, `--run` and `--link` (spec §4.12.9).

- One codegen path serves every mode (§3.3). The backend declares the trace
  entries as imports, and each resolves from the intrinsics catalog (§4.1).
- `crates/cranelisp-exe-bundle/src/lib.rs` force-links
  `cranelisp_intrinsics::trace`, so a linked executable holds the bodies.
- Nothing in the frontend or the binary rejects `trace` by mode.

## 3. Pipeline

Frontend → typecheck → backend → intrinsics. The binary supplies the covered
set (§5.1.1) and nothing else (§4.3).

### 3.1 Frontend

`crates/cranelisp-frontend/src/ast_builder.rs::build_trace` accepts exactly one
body operand, with an optional `:Type` ascription, and produces `Expr::Trace`.
A quoted `'(trace x)` is data: quoting desugars it before the builder sees it.

### 3.2 Typecheck

`crates/cranelisp-typecheck/src/infer.rs::infer_trace` infers the body for its
constraints and gives the expression the type `Trace`. Typecheck makes no
nesting check; nesting is decided at run time (§6).

### 3.3 Backend codegen

`crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace` emits
this sequence for one form:

1. **Discovery** (§5) over the modules the form covers, grouped by the module
   whose table holds each slot.
2. **`cranelisp_trace_begin()`**, the form's first call. Its result, the
   form, is passed to every swap and to the collect (§6).
3. **Per group:** call
   `cranelisp_trace_swap_got(form, got_base, n, slots, wrappers, originals)`.
   The form's emitted code loads no slot and writes neither buffer (§3.5).
4. **The body**, compiled as any expression and never in tail position.
5. **Per group, in reverse:** `cranelisp_trace_restore_got`.
6. **One collect entry**, chosen by the body's static type, exactly once and
   last. It receives the form and the body's value, with a descriptor where
   the type needs one, and returns the form's `Trace` (§3.6).
7. **The release of the body's value**, which the collect call borrowed: the
   release every value of that type gets.

A form whose discovery selects nothing emits steps 2, 4, 6 and 7 only. No
program reaches that path, because every covered set holds `primitives`
(§5.1).

**A wrapper** calls `cranelisp_trace_enter` with the frame name, hands each
argument to a typed parameter entry, calls the original through
`originals[i]`, and hands the result to a typed exit entry before it returns
it. It holds no formatted String and never calls through the swapped slot,
which holds the wrapper itself
([trace codegen §5.3](../backend/trace-codegen.md#53-the-wrapper)).

**The buffers are per site, not per invocation.** A wrapper is entered through
the GOT with the traced function's arguments only, so it reaches its original
through static data. Every invocation of a site, on any thread, shares one
`originals` buffer per group.

- **`originals` has one writer**, a recording form's swap, and one kind of
  reader, the site's wrappers
  ([row TR-3](interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3)).
- **`wrappers` is read-only data.** Its entries are function-address
  relocations, and nothing writes it.
- **A form that does not record writes nothing.** So a site entered again
  while it records, and a form at a second site on any thread, leave the
  recording's originals intact (spec §4.12.5). Grade: structural for the
  single writer, since no emitted store exists. That a recording swap saves a
  table holding no wrapper rests on the emitted order, every restore before
  the collect.

**Every address is a relocation.** GOT bases, buffers, name bytes and
descriptor blobs are data symbols referenced through a `global_value`. Nothing
bakes an address of the compiling process, because a linked binary runs in
another process. The `primitives` GOT is an exported static slab
(`crates/cranelisp-primitives/src/lib.rs::PRIMITIVES_GOT_SLAB`), so it swaps
like any other module's.

### 3.4 Display descriptor

Rendering a captured value needs constructor names and field layouts, which
live in the symbol tables. The backend holds the tables at codegen and the
runtime must not, so the backend bakes what the renderer needs.

- **Contract.** The backend bakes one self-contained descriptor per traced
  parameter and result, with the call site's concrete type arguments
  substituted. The runtime walks the descriptor and the heap value with no
  symbol-table access and no thread state
  (`crates/cranelisp-intrinsics/src/trace_format.rs`).
- **Ownership.** `DisplayDescriptor` and `DescriptorKind` belong to
  intrinsics, the crate that reads them
  ([Principle 15](principles/15-facade-types-live-with-behavior.md)). The
  backend reads the layout from their rustdoc. A size change on either side
  fails a compile-time assertion.
- **Kinds.** `Int`, `Bool`, `Float`, `String`, `Fn`, `Vec`, `Adt`, and
  `Io`, and `TypeVar` for a type with no concrete instantiation, which renders
  the bare word. A nested `IO` value renders `#io` and a function value
  `#closure`.
- **One encoding for both modes.** A descriptor tree is a flat blob whose
  internal links are self-relative offsets. It holds no absolute address, so
  it is identical as a JIT data symbol and in a cached object.
- **Recursive types terminate.** The backend degrades a cycle's back-edge to
  `TypeVar` and bounds depth with `MAX_DESCRIPTOR_DEPTH`.
- The REPL's result display (`src/display.rs`) is not involved in capture. The
  two renderers share the display format, not code;
  [display protocol](display-protocol.md) extends this descriptor.

### 3.5 GOT copy-swap and completeness by construction

For a recording form, `cranelisp_trace_swap_got` copies the module's live GOT
to a saved buffer and writes `originals[i]` from the saved entry of each
traced slot. It then builds a copy with the wrapper address at each traced
slot whose saved entry is not empty, and installs it over the live GOT in one
copy. The originals are written first, so no wrapper is reachable before its
original is in place. For an unrecorded form the swap reads and writes nothing
(§6). `cranelisp_trace_restore_got` copies the saved buffer back and frees it.

**A call is recorded when the slot it loads holds a wrapper.** A call site
loads its callee's slot from the table of the module that holds the callee's
entry (`crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call`).
So a form records a call when it swapped that table, wherever the call was
written and however the callee was reached: directly, through a closure,
through a trait method or as a function value. A callee's own recursive calls
are recorded the same way.

**Why every slot of a covered table, and not the body's static callee graph.**
A call through a closure, a trait method or a function value is invisible to a
static graph, so a trace narrowed to it would drop calls silently. The user
accepted the consequence that library functions and extern primitives appear
in trace trees. Any future filtering proposal must answer this.

**Every call to a slotted function goes through its slot.** Completeness rests
on this backend obligation, which includes the wrapper the backend generates
when a named function is used as a value. A direct call would save one load, a
constant factor the dev tier does not keep
([Principle 27](principles/27-dev-tier-optimises-only-against-blow-up.md)).

- Grade: measured.
  `crates/cranelisp-backend/src/compiler/control_flow/fn_as_value/slot_call_tests.rs::wrapper_over_same_unit_target_calls_through_its_slot`
  repoints a slot after compilation and observes the call follow it;
  `tests/trace.rs::s124_1088_value_subject_run` and its `link` and `repl`
  siblings observe the frame in every mode.
- The obligation is not structural: a new emission site that calls a slotted
  function by its function id still compiles. Interior:
  [compile-to-module §12.2](../backend/compile-to-module.md#122-every-call-to-a-slotted-function-goes-through-its-slot).

**Wrappers are process-wide.** The GOT is shared by every thread, so a thread
that does not hold the role also calls through wrappers while a trace is
active. Enter and exit do nothing there (§4.2, §7).

### 3.6 The root's result

The node a form returns carries, as its result, the canonical display of the
body's value (spec §4.12.2).

- **Who owns what.** The root is the runtime's, so the runtime writes its
  result. The backend holds the value and its type, so it supplies the value
  and a descriptor. The closing call carries both, and no datum changes owner.
- **The entries.** `cranelisp_collect_trace_{int,float,bool,described}`, one
  per representation of the body's value. Each takes the form and the value;
  the described entry also takes the blob root for the body's static type.
  The value is borrowed, and the emitting site releases it after the call.
  Signatures:
  [row TR-2](interfaces.md#the-forms-start-row-tr-2) and the source rustdoc.
- **One call finishes a form.** The backend does not ask whether the form
  recorded. The value arrives in both states, so each can render it.
- **Two states.** Recording: `::trace::`, the recorded children, the elapsed
  time and the rendered value. Unrecorded (§6): `::untraced::`, no children,
  the elapsed time and the rendered value.
- **The release drops what the value owns.** Step 7 of §3.3 runs the type's
  drop glue. Grade: measured, by
  `crates/cranelisp-backend/src/compiler/trace_codegen/tests.rs::trace_root_release_balances_an_owning_value`
  and `tests/trace.rs::s124_trace_owning_record_cold` with its siblings.
- **Evidence for the result.** `tests/trace.rs::s124_trace_root_call_cold` and
  its siblings, in every mode, cold and cached.
- **The emitted call sequence is persisted.** A cached object holds it, so a
  change to the sequence or to an entry's parameters changes
  `CACHE_SCHEMA_VERSION` in the same change-set
  ([Principle 14](principles/14-ffi-layout-discipline.md)).

## 4. Intrinsics runtime

### 4.1 The trace bodies and the catalog

`crates/cranelisp-intrinsics/src/trace.rs` hosts the begin, swap, restore,
enter, parameter, exit and collect entries and the five field readers
`cranelisp_trace_{name,params,result,children,nanos}`.
`crates/cranelisp-intrinsics/src/trace_format.rs` hosts the descriptor walk
and the scalar renderers; it publishes no entry.

- They are intrinsics: string-named targets of backend-emitted calls
  ([BC §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics),
  invariant 12). They publish through
  `crates/cranelisp-intrinsics/src/catalog.rs::intrinsics_table` like every
  other intrinsic.
- **The catalog owns the names.** JIT construction, cache-hit load and `--link`
  all resolve from it, so a renamed or dropped entry is a catalog test failure
  and not an unresolved symbol at run time.
- `consume_trace_call`, the drop helper for a `TraceCall`, lives beside the
  bodies. The `drop` module does not reference it.

### 4.2 Trace stack and thread ownership

- **The role.** `TRACE_THREAD_ID` holds the id of the recording thread, or 0.
  One crate-private predicate, `this_thread_records`, answers "does this
  thread record" for every reader: enter, the parameter and exit entries, and
  spark admission.
- **The stack.** `TRACE_STACK` mirrors the open calls of the recording form.
  Enter pushes a frame. Exit pops it, stamps its elapsed time, builds its
  `TraceCall` and appends it to the parent's children. Collect pops the root
  and returns the tree.
- **Only the role holder pushes or pops.** That keeps one stack coherent
  without per-thread stacks. The recording form's collect pops its root before
  it releases the role.
- **A form is wholly recorded or wholly unrecorded.** Begin decides once and
  the form's handle carries the decision ([§6](#6-nested-trace)).

### 4.3 The binary hosts nothing

The binary contributes no trace body, registration, formatter or discovery
([BC §6](bounded-contexts.md#6-binary-int-src-cratescranelisp-exe-bundle)).
It computes the covered set (§5.1.1) and loads `core.tracing` as ordinary
library code. `discover-tests` is not part of this family
([test discovery](test-discovery.md)).

## 5. Discovery — swap every symbol table

`discover_traced_fns_from_tables` runs when a form is compiled, over the
modules the form covers (§5.1). It applies no reachability filter.

1. Select every entry that claims a callable GOT slot and whose scheme is a
   function. Selection reads the slot **claim**, never the slot's contents.
2. Take arity and parameter and result types from the scheme. Descriptors are
   baked from them.
3. Name the frame as spec §4.12.4 requires: an authored entry's own qualified
   name, and for an instance of a generic function its template's name, read
   from [`template_owner()`](interfaces.md#an-instances-template-owner-row-b16).

**The traced set is a function of the program, not of compilation order**
([Principle 11](principles/11-single-pipeline-mode-parameters.md)).

- Slot claims are fixed before codegen in every mode. Slot contents are not: a
  batch compiles a module's functions before it publishes any of them, while
  the REPL published them in an earlier input.
- Whether a slot holds code is therefore decided when the form runs, from the
  table the swap saves (§3.5). An empty slot stays empty and gets no wrapper,
  so no wrapper calls a null original.
- Selecting by contents made the set depend on compilation and cache-restore
  order. Do not return to it.
  Interior: [trace codegen §1](../backend/trace-codegen.md#1-the-traced-set-is-fixed-by-slot-claims-not-by-slot-contents).

Reading the address from the slot is what includes extern primitives without a
special case: their entries carry no code, and their pointers live in the
`primitives` GOT.

### 5.1 Which modules a form covers

**A form covers its own module, every module that module's reference edges
reach transitively, and `primitives`** (user ruling, 2026-11-19; spec
§4.12.3).

A module's **reference edges** are the modules it makes an image load: each
module it imports or re-exports names from; each module it calls into,
including one named only by a qualified reference; and the prelude, when the
module resolves names through the prelude fallback. A declared child the
module neither imports nor calls is not an edge. Int owns the enumeration
([int §7.6.4](../int/int.md#764-reference-edges-and-the-covered-trace-set-row-b10)).

- **The entry file and the REPL prompt cover the whole program**, because
  every module the program loads is reached from there by a reference edge.
- **A library form takes the same rule** (user ruling, 2026-11-30). It covers
  the library's module and what that module reaches. It records a call inside
  a function its caller passed exactly when that call loads a slot from a
  covered table (§3.5), for example a call to an extern primitive or into a
  module the library also reaches. No rule forbids those frames and no
  mechanism adds the caller's other modules.
- **`macros` is outside every set.** It has no object and no image defines its
  GOT.

**The two constraints the rule satisfies.**

- **An object may reference only a GOT that every image holding it defines.**
  A form imports `__cranelisp_got_{M}` for each module it swaps, and a restore
  loads exactly the reference edges
  ([int §7.1](../int/int.md#71-cache-hit-flow-inside-register_module)). A set
  wider than the edges fails a warm start with an unresolved symbol;
  `tests/trace.rs::s124_1078_subject_run` holds it.
- **The set is a function of the program.** It is derived from the module's
  validity record ([int §7.6](../int/int.md#76-dependency-record-and-validity)),
  not from what happens to be loaded when the form compiles, so it is the same
  cold, warm and in every mode.

**The form's module is the module whose source holds the form.** It is not
always the module whose batch compiles it.

- A generic function is instantiated in the module that demands it, with a
  slot in that module's table
  ([monomorphisation §3.7](../typecheck/monomorphisation.md#37-cross-module-body-recheck-scoping)).
  A form in its body was written in the template's module and covers that
  module's set. Coverage therefore does not depend on whether a function is
  generic.
- An instance belongs to its template's module for coverage as well. A form
  records an instance whose template is defined in a covered module when the
  instance's slot is in a covered table or in the table of the module being
  compiled. So a generic library function that calls its own generic helper
  records the helper (`tests/trace.rs::s124_1086_helper_run` and its
  siblings).

**The set is rooted at the finished module.** A form's set is the closure from
the reference edges of the whole file, wherever the form stands in it, because
an import takes effect for the whole module
([spec §8.3.10](../../spec/08-modules.md#8310-placement)).
`tests/trace.rs::s124_finished_module_qualified_run` and its eight siblings
hold it.

- **A form in a macro clause body is the exception.** A `defmacro` publishes
  at its source position, so its batch passes the closure as of that
  position, a subset. The modules it lacks are reached only through the
  file's later forms, which the clause cannot call.
  - Grade: asserted. It does not cover a function value the clause obtains at
    run time from a module outside that closure.
  - Falsifier: a form in a clause body records fewer frames compiled cold
    than run from a restored object.

**Members that have not published.** The set is read from members' slot
claims, and a member fixes its claims when it publishes. Int waits for an
unpublished member before the batch
([int §7.6.4](../int/int.md#764-reference-edges-and-the-covered-trace-set-row-b10)).
Two members are read as they stand:

- **A failed member**, which publishes nothing further. Reading it is safe: a
  slot that holds no code gets no wrapper (§5).
- **The prelude, for a module the prelude's own publication waits on.** A wait
  would deadlock
  ([int §6.12](../int/int.md#612-the-implicit-prelude-dependency)). The batch
  covers the prelude as it stands and does not follow its edges. The object
  pass is on no publication path and waits for every member, so the module's
  object, a restore of it and a linked image cover the full set.

**Two orderings need their own mechanism** for a first launch to record the
frames a restored one does (spec §4.12.9). Int owns both
([binary design §6](../int/s125-binary-clean.md#6-commit-planning-1090-and-the-1087-control)).

- **A first launch through the prelude.** The first batch of a module compiled
  while the prelude is unpublished cannot cover a module reached only through
  the prelude. Commit planning flags that batch, and its trace-bearing
  targets are owed a recompile, drained once the prelude publishes
  ([§6.2](../int/s125-binary-clean.md#62-1087-the-owed-trace-recompile)).
  It is visible only for a call, through a function value passed in from
  outside, into such a module; the population is the declared children of
  modules the prelude depends on.
  - Module rows: the owed-set and drain rows of
    `src/worker/tests.rs::covered_set_at_planning`, among them
    `a_published_prelude_blind_batch_is_owed_until_drained`.
  - End to end: `tests/trace.rs::s124_1087_subject_run_first_launch` and
    `s126_1087_subject_repl_first_launch`, each against its restored or
    linked controls.
- **A mixed restore.** A form compiled while a module reached only through a
  restored module is still compiling covers that module only once it has
  published. Commit planning snapshots the unpublished set before it copies
  the live tables, and counts a member as published only if it was at the
  snapshot and still is
  ([§6.1](../int/s125-binary-clean.md#61-read-publication-before-the-tables-1090)).
  - Grade: asserted. It relies on the publisher writing a live table before
    the scheduler marks the module published.
  - Falsifier: a reading of the publication path that shows the reverse
    order.
  - Module rows, which guard the race:
    `src/worker/tests.rs::a_member_publishing_after_the_table_copy_is_a_gap`,
    with `a_member_published_before_the_table_copy_is_covered` as its
    control.
  - End to end: `tests/trace.rs::s124_1090_mixed_restore_subject`
    corroborates the mixed-restore state and its recorded frames. It reaches
    that state through a live table for the restored module's dependency
    ([int §7.6.5](../int/int.md#765-a-regenerated-modules-key-r-meta-span)),
    so it does not reach the publication window.

#### 5.1.1 How the set reaches the backend

Int owns the reference-edge enumeration and decides which module holds each
form. The backend receives the result and composes no copy of either
([Principle 7](principles/07-single-source-of-truth.md)): two enumerations
that drift produce an unresolved symbol on a warm start only.

**The set travels with each target.**

```rust
/// One callable to compile and the modules a trace form in its body covers.
pub struct CodegenTarget<'a> { /* private fields */ }

impl<'a> CodegenTarget<'a> {
    pub fn new(
        target: &'a CallableTarget,
        trace_modules: &'a BTreeSet<ModuleFullPath>,
    ) -> Self;
}
```

`compile_to_module` takes `targets: &[CodegenTarget<'_>]`. Rustdoc on
`crates/cranelisp-backend/src/lib.rs::CodegenTarget` is the exact contract.

- **Meaning of `trace_modules`.** Every module a form in that target's body
  covers: the module whose source holds the body, the closure of its finished
  reference edges, and `primitives`. It is the whole set. The backend adds no
  module and privileges none by name.
  - It is passed for every target, whether or not the body holds a form.
  - A batch passes a subset only where §5.1 admits one.
  - An empty set means a form that swaps nothing. Only a test fixture passes
    one.
- **Producer.** The binary's two production callers: the JIT caller in
  `src/worker.rs` and the object pass in `src/session_v4/nice_worker.rs`.
  The module that holds a target's body is the arm's
  `CallableArm::template_module()`, and the batch's module where that is
  `None`. Both callers derive each set with one crate-private function over
  the enumerator that the restore walk also reads.
- **Consumer.** The backend's discovery reads the table of each listed module
  whole. Where the module being compiled is not listed, it reads from that
  module's table only the instances whose `template_module()` is listed. A
  listed module with no table is a located codegen error, not a skip.
- **What an object may reference.** A target's set is inside the closure of
  the module being compiled, because that module demanded the instance and so
  reaches the template's module. The first constraint of §5.1 holds.

**Rejected, with the reason.**

- *Whole-program coverage from a library form.* It needs a registry of
  wrappers in every object and image, a cost every program pays. The
  2026-11-30 ruling against delegated tracing closes it.
- *A map from module to set, with the backend finding each target's module.*
  A missing key is expressible, and two crates would each decide which module
  holds a body.
- *One `compile_to_module` call per module of origin.* A batch is one unit:
  its bodies call one another by function identifier.
- *Instantiating a generic in its template's module.* It moves slot ownership
  in typecheck.

## 6. Nested trace

**Ruled by the user: S126-Q4 (2026-11-30), and S124-Q18 kept (2026-12-01).
In the uncommitted S126 Phase 5 working tree (2026-12-01), except the swap's
`originals` parameter ([Not yet in source](#not-yet-in-source)).**

- The first form to activate is the **active trace** until it completes.
- A form entered while a trace is active evaluates its body normally and
  returns an **unrecorded** trace: a root named `::untraced::`, with no
  parameters and no children, whose result is the display of the body's
  value. This holds whether the form is nested lexically, reached through a
  call, or entered on another thread.
- The active trace's coverage alone decides what is recorded. Calls made in an
  unrecorded form's body on the recording thread go through the active
  trace's wrappers and appear in its tree.
- A form entered inside an unrecorded form on the same thread is unrecorded
  too, even after the active trace has completed (S124-Q18).
- Nothing raises. Same-thread nesting and cross-thread concurrency are one
  case.

**What the ruling needs.** The runtime must know where a form starts and
which form a swap or a collect belongs to. It cannot infer either from swap
calls: on the recording thread an inner form's first swap and the outer
form's next one are the same call, and a form that swaps no slot makes no
call before its collect.

**The mechanism ([row TR-2](interfaces.md#the-forms-start-row-tr-2)).** The
backend emits one call at the start of every form. It returns the form's
state, which the form's swaps and its collect take:

```text
form   = cranelisp_trace_begin()
per group:            saved = cranelisp_trace_swap_got(form, got_base, n, slots, wrappers, originals)
body
per group, reversed:  cranelisp_trace_restore_got(got_base, saved)
node   = collect(form, value, …)
```

- **Begin decides once.** If no trace is active and the thread has no
  unrecorded form open, the form takes the role and the runtime pushes its
  `::trace::` root. Otherwise the form is unrecorded.
  The decision does not change for the life of the form.
- **Swap and collect read the form's handle, not the thread.** An unrecorded
  form's swaps install nothing and write no buffer (§3.3). Its collect builds the `::untraced::` root from the
  value and touches neither the role nor the stack.
- **Every form emits the same sequence.** The backend does not ask whether a
  form records.
- **Every form has a start**, so every root has an elapsed time.
- **One per-thread fact**: that an unrecorded form is open. Begin reads it,
  and an unrecorded form's begin and collect write it.

## 7. Strict evaluation within the trace extent

Ruled by the user on 2026-11-16; spec §4.12.2 item 2; in source.

**The fault it prevents.** Wrappers are process-wide (§3.5), so a traced
callee that sparks would run its calls through wrappers on worker threads,
where enter and exit do nothing. Those calls would be missing from the tree,
and the tree would depend on scheduling.

**The contract.**

1. **No spark is admitted inside a trace's dynamic extent.** From the moment
   the role is taken to the form's collect, every evaluation reached from the
   body is strict and sequential on the role thread, including code compiled
   outside the form. The extent is dynamic, so the decision is the runtime's:
   emitted code cannot know at compile time whether it runs under a trace.
2. **No wrapper allocates before it has a consumer.** A wrapper that will not
   record formats nothing. This is what makes a wrapper reached on any other
   thread leak-free.
3. **The recorded tree is a function of the program**, not of scheduling. A
   trace does not show how the program parallelises, and its timings are
   sequential. Recording worker frames needs a cross-thread merge and makes
   the tree depend on scheduling; it is revisited when a need arises.
4. **Other threads keep their parallelism.** Rule 1 is decided per thread.

**Placement.** Both rules live in existing intrinsics and add no emitted call.

- Rule 1: `cranelisp_spark_budget_try_reserve`, the gate every lenient spark
  passes, declines while the calling thread holds the role. With spark
  statistics on, the decline is counted in its own `trace_declines` field.
- Rule 2 holds by construction: a wrapper hands each value to the runtime
  and never holds a formatted String, and the parameter and exit entries
  render nothing on a thread that does not record.
- The backend does not branch on recording state. That would need a query
  entry and a second reading of a fact intrinsics owns.

Interiors: trace codegen §2 and
[trace runtime](../intrinsics/trace-runtime.md). Evidence:
`tests/trace.rs::trace_records_every_call_of_spark_admitted_callee` and
`tests/trace.rs::traced_spark_admitted_callee_releases_every_formatted_string`.

**Residual (asserted, with a named falsifier).** An IVar created before the
trace began and forced inside it runs on whichever thread claims the cell. If
a worker claims it, its calls are unrecorded and the tree depends on
scheduling, against rule 3. Nothing leaks; the falsifier of that claim is the
backend's
([trace codegen §2](../backend/trace-codegen.md#2-the-trace-extent-and-the-wrappers-allocation)).
Closing the scheduling dependence is not scheduled.

## 8. Change history

Ordinary history is in Git. The rulings that shaped the mechanism:

- **2026-06-04.** Root special form; runtime hosted in intrinsics; descriptors
  baked at codegen; every symbol table swapped; every build mode including
  `--link`. Decision 40's trace half is withdrawn
  ([label index](decisions/README.md)).
- **2026-11-16.** Strict evaluation within the extent (§7).
- **2026-11-19 to 2026-11-22.** The covered-set rule and selection by slot
  claim (§5, §5.1); the set per target (§5.1.1); the slot obligation (§3.5);
  the root's result (§3.6); the unrecorded root's name and result (ACT-1110).
- **2026-11-30.** S126-Q4 replaces the nested-trace error with the unrecorded
  trace (§6). The library ruling states the form's purpose and removes the
  rule that a library form must not record calls in a caller-passed function
  (§2.3, §5.1).
- **2026-12-01.** Row TR-2 approved in its handle form; S124-Q18 kept (§6).
  Row TR-3 approved: the swap fills the site's `originals` buffer and emitted
  code writes neither buffer (§3.3, §3.5).
