# Macro expansion ownership

**Status.** Adopted cross-context contract, landed (S76 W-Macro; checkpoint
amendment 2026-09-03). Owner `arch`. This document states which context owns
each half of macro expansion and why the split is shaped as it is. *When* a
macro is available and the source-ordered checkpoint sequencing are the
[macro availability model](macro-availability-model.md); the binary's
expansion-loop interior is
[macro recognition and execution](../int/int.md#68-pass-1-macro-recognition-and-execution) and
[quote shield](../int/int.md#66-pass-1-quote-shield).

**S130: a template's names bind where the macro is defined** (user ruling
"Q57. B"; [boundary types, row MH-1](interfaces.md#a-macro-templates-references-row-mh-1)).
Every step is in source: the carrier, `ReferenceScope`, in
`cranelisp-types`, and the binary's half, with its gate met. A clause's result is stamped as
it is read back (`src/marshal.rs::take_clause_result`, from
`src/expander.rs::invoke_recognized`, the one stamping site), and the
fixed-point pass is `src/expander/template_scope.rs`. The path rewrite is
gone. §1.1 states the contract.

## 1. The split

Macro expansion is two jobs with one seam between them.

| Job | Needs | Owner |
|---|---|---|
| **Recognise** — is this head a macro, and which canonical `FQSymbol`? | Symbol-table lookup over committed tables, import and alias walk, prelude fallback | `cranelisp-types` query (`ResolutionScope::resolve_macro_head`), called by the binary |
| **Execute** — turn (macro identity, argument `Sexp`s, call span) into one output `Sexp` | The compiled clause's GOT address, `Sexp`↔heap marshalling, the runtime panic slot | The binary, privately (`JitMacroExpander`) |

The two jobs communicate through exactly two values: **down** = (identity,
argument `Sexp`s, call span); **up** = the output `Sexp`, each symbol
carrying its scope (§1.1). Neither carries a type that inverts the
dependency graph.

**Where the walk runs.** The binary's Pass-1 expand loop
(`src/expander.rs::expand_sexp_recursive`, driven from
`process_form::process_cluster_once` through
`process_form/macro_resolution.rs`) walks each form, recognises heads, executes
committed clauses through its one executor, rebuilds the
result and re-enters to fixpoint — nested macros and structural results
(`(begin (defn …) (defmacro …))`) alike. The expansion depth bound lives in that
loop. Only when no macro head remains does one `check_forms` call receive the
fully expanded non-macro `ParsedEntry` list. Each direct or expansion-produced
`defmacro` is prepared, checked, compiled and published as one module-local
checkpoint inside the same loop, before later forms expand
([availability model](macro-availability-model.md) §3, §5).

### Per-context obligations

- **Frontend** — syntactic only: `parse`, `Sexp` → AST building (`build_form`,
  `build_forms`), which lowers every template on the way, and
  `synthesize_macro_clause_defn`, which gives one macro clause as a finished function.
  The name an `x#` stands for is made in that function, from the identity of the call
  that the binary passes to it
  ([row GM-2](interfaces.md#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2)). It consults no symbol table, recognises no
  macro head and calls no compiled clause (BC §1 invariant 2). There is no
  frontend `expand` entry and no frontend expansion error type.
- **Types** — owns the recognition query. `resolve_macro_head` is the typed
  macro projection of the one resolution query (BC §7). Execution has no type
  here, because it crosses no boundary (§2).
- **Typecheck** — receives fully expanded non-macro forms and never sees a
  macro invocation. Its only macro-adjacent work is checking a `defmacro`'s
  synthesised clause definitions as ordinary `defn`s when the binary prepares a
  checkpoint, and reading a reference's scope (§1.1). It executes no macro and calls no recogniser: the
  `check_forms` frame is a pure two-pass over already-expanded entries, which
  is what keeps its cluster commit atomic (BC §2 invariant 11).
- **Binary** — owns the one executor (`JitMacroExpander`: clause selection,
  marshal, call, unmarshal, fresh synthetic spans), gives each invocation its
  identity, owns the expand loop, the quote shield,
  the scoping of an expansion's symbols (§1.1) and checkpoint publication (BC §6).

### 1.1 Whose names an expansion holds

A symbol carries a `ReferenceScope`: `Enclosing`, or `Module(m)`, meaning
"read this name as written at `m`'s top level". The scope travels as
structure from the expansion to the one resolver
([Principle 24](principles/24-resolve-once.md)); no context rewrites a name
to carry it.

| Context | Obligation |
|---|---|
| Binary, as an expansion returns | Every symbol of the result that is not an argument's own symbol carries `Module(defining module)`. An argument's symbol returns with the scope it went in with |
| Binary, when a form is fully expanded | A template symbol bound by a binder of the same expansion, and a reference to a name the same expansion declares, return to `Enclosing`. A scoped macro head is recognised with its module as referring. A module-phase declaration in a macro's output is refused |
| Frontend | Copies a symbol's scope onto the reference node it builds, and reads it nowhere else. Writes `Module(macros)` or `Module(primitives)` on the references that are its own, in a lowered template and a synthesised clause. A binder, a declaration name, a syntax head, a type variable and quoted data ignore it |
| Typecheck | Reads a `Module(m)` reference at `m`'s top level through the one resolver, and judges access from the module being compiled. It is told nothing else about macros |
| Typecheck and backend, after resolution | A variable is local or global by its `VarRef`. The monomorphic view holds no spelling to ask again ([row MH-1b](interfaces.md#a-resolved-variable-has-no-second-name-row-mh-1b)) |

The binary writes no path: a template symbol keeps its spelling and
carries its scope. The interiors are
[expansion qualification §5](../int/expansion-qualification-scope.md),
[reference scope](../frontend/reference-scope.md) and
[typecheck §3.10](../typecheck/typecheck.md#310-a-reference-read-at-a-named-module-row-mh-1).

## 2. Execution is private to the binary

The binary's expand loop is the one caller of the executor, and both are in one crate,
so no shared type stands between them. `JitMacroExpander::invoke_expansion`
(`src/expander.rs`) and its error type are crate-private.

- **No shared trait.** `cranelisp-types` held one, `MacroExpander`, until S130. No
  other crate implemented or called it ([row ME-1](interfaces.md#the-macro-execution-trait-leaves-row-me-1)).
  *Reopened by:* a second crate that must run a macro.
- **The result is a raw `Sexp`**, with which of its symbols are the caller's text
  (§1.1). A classified return (`Vec<ParsedEntry>`, or an expression-versus-structural
  enum) would make the execution side know about form classification and duplicate the
  re-walk the loop must do anyway, because a result may contain further macro calls at
  any depth.
- **A trap in a clause ends the process.** It is not recovered at the call
  ([binary design §8.1](../int/s125-binary-clean.md)).
- **No new crate.** A `cranelisp-marshal` bridge crate was rejected by the user
  (S76): it would re-export the allocator and signal machinery across a
  types-stable surface.

Dependency graph, unchanged and acyclic: frontend, typecheck and the binary each
depend on types, and the binary depends on typecheck.

## 3. Why the loop is the binary's, not `check_forms`'

The first S76 design pass left open whether the `Sexp` walk should run inside
`check_forms` (typecheck re-classifying structural results against its staging)
or in the binary before it. The user locked the second shape on 2026-06-03
([availability model](macro-availability-model.md) §4, §5). The reasons
still bind:

- **No frontend dependency in typecheck.** Rebuilding an expansion result into
  `ParsedEntry`s needs `build_form`; typecheck depends only on types (BC §2).
  Running the loop in the binary keeps `build_form` where it may be called.
- **Cluster atomicity stays a true statement.** `check_forms` registers
  signatures and checks bodies in one frame against orchestrator-owned staging,
  committed atomically. A macro invocation inside that frame would need a
  committed clause mid-cluster; keeping expansion outside it, over committed
  clauses only, leaves the non-macro commit untouched (Decision 44, BC §2
  invariant 2).
- **Same-module non-macro definitions are unavailable at expansion.** A clause
  may call dependency-module definitions and same-module macros, never a
  same-module `defn`. This removes the case (an empty GOT slot for an
  uncompiled same-module helper) that the S76 concrete trace found rather than
  patching it with a pre-invocation callee compile; the dead
  `block_for_macro_codegen` path was deleted, not wired
  ([availability model](macro-availability-model.md) §2).
- **One walk.** The frontend's structural-walk skeleton was deleted rather than
  kept private: two implementations of the same walk in two crates is a
  Principle 7 drift source. The bare-name "probe every module" lookup it
  carried was replaced by the current-module-view query (Principle 17).

## 4. Where the contract manifests

| Carrier | Content |
|---|---|
| `crates/cranelisp-types/src/resolve.rs` | `ResolutionScope::resolve_macro_head` |
| `src/expander.rs`, `src/process_form/macro_resolution.rs`, `src/process_form/macro_clause.rs` | The expand loop, recognition wrapper with prelude fallback, `JitMacroExpander`, checkpoint preparation |
| [Bounded contexts](bounded-contexts.md) §1, §2, §6, §7 | Per-context statements and invariants |
| [Boundary types](interfaces.md#macro-execution) | What of macro expansion is public, and what is not |
| [Compilation sequence](sequences/exec-flow-compilation.mmd) | The three-pass model with Pass 1 in the binary |
| `src/AGENTS.md` §Macro expansion | Binary-side conventions: single executor, quote shield, qualification walk |

## 5. Retired section remaps

Earlier revisions of this document carried the S76 deliberation. For readers
holding an old citation:

| Old section | Now |
|---|---|
| §1 The decision; §2 Two jobs; §2.1 Frontend; §2.2 Typecheck | §1 |
| §2.3 Int after the split | §1 "Binary" and §2 |
| §3 The callback boundary type | §2, which states why there is none |
| §4, §4.1, §4.2 structural re-entry; §4.3 the build_form subtlety and its pinned decision; the withdrawn §4.4 callee-codegen step | §3 |
| §5 cascade map | §4 (current carriers; the migration rows are Git history) |
