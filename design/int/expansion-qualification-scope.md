# Expansion-pass qualification is scope-aware

After a cross-module macro expands, int qualifies the bare references the
macro itself wrote against the macro's defining module, so that the consuming
module's typecheck can resolve them. The walk qualifies the macro's free
references only. It never qualifies a binder, a local read, quoted data or the
caller's own text passed through as an argument (§2.7). The paired frontend
reject is `design/frontend/binder-head-reject.md`.

> **Status, 2026-12-16: §5 is built** (S130 Wave 3e, row MH-1's change-set
> B; gate met). The rewrite that §1 to §4 describe is deleted with its file,
> the former `qualify.rs`; those sections are kept as the record of what it
> did and why, and no longer describe source. Current source, read
> 2026-12-16:
> - stamping, as a clause's result is read back: `src/marshal.rs`
>   (`take_clause_result`, its unmarshal walk and `caller_text`);
> - the expansion ids and the fixed-point pass, with §2's binder model:
>   `src/expander/template_scope.rs` (`pass_group`, `pass_expansion`,
>   `declarations`);
> - a head recognised at its scope's module:
>   `src/process_form/macro_resolution.rs`;
> - the hold and the group's checkpoints: `src/process_form/form_walk.rs`
>   and `src/process_form/entry.rs`;
> - the `/expand` display: `src/repl/commands.rs` (§5.11).
>
> **§6 is built** (2026-12-22): the binary's half of generated `x#` names.

## Open questions

- **For `spec`, not blocking.** Spec §8.6.1 and §9.3.4 together imply that a
  caller's argument keeps the caller's scope, and §2.7 builds on that reading.
  No clause says so outright, and none defines which output symbols count as
  the caller's. §2.7 counts a symbol as the caller's only when the macro
  passed the caller's own symbol through. A name the macro spells from the
  caller's text is the macro's.

## 1. Context

*Historical (the rewrite is deleted; see the status note above).* The
former `qualify_expansion` ran once per expansion of a
macro from another module. It ran as that expansion returned, against the
macro's one defining module and before re-expansion
([the binary clean and green](s125-binary-clean.md) §5.2), so it is the one
qualification site for the compiler and `/expand`. It rewrites a qualifying
bare symbol to `<home>/<name>`.

- **Without scope, it rejects valid programs.** `(defn greet [name] (str "hi"
  name))` would qualify the parameter to `primitives/name`, which the frontend
  rejects as a qualified binder.
- **The ruling.** A binder introduces a name and carries no resolved identity,
  so qualification never applies to it (Principle 24 corollary).

## 2. Design

### 2.1 The rule

Qualify a bare symbol **iff it is a free reference the macro wrote**. A symbol
in the current lexical scope (`shadows`) is either a binder or a local read of
one, and is held verbatim. A free symbol is qualified only when all of these
hold:

- it is not caller text (§2.7);
- it is bare, and not an annotation or `_`;
- a defining module's table has it;
- the current module does not already provide it.

### 2.2 Walk shape

`qualify_scoped` mirrors the expander's `expand_scoped` one-to-one, and the
public entry seeds an empty scope.

- **A symbol** is held verbatim if it is in scope. Otherwise it is qualified by
  §2.1.
- **A quoted list** is shielded (§2.4).
- **A `defmacro` head** is shielded (§2.6).
- **A binding-form head** holds its binder slots verbatim, extends the scope
  with the names they introduce, and qualifies its value and body children
  under the extended scope.
- **Any other list or bracket** recurses under the unchanged scope.

### 2.3 Binder enumeration

| Form | Binder slots (verbatim) | Reference slots |
|---|---|---|
| `defn`, `defn-` | the name; each bare non-annotation parameter | the body, under parameters plus the name (§2.5) |
| `fn`, `lambda` | each parameter | the body |
| `let` | each binding name, added to scope sequentially | each value, under the scope so far; the body |
| `match` | each pattern variable (a bare lowercase symbol, or a constructor pattern's argument symbols); `_` and uppercase symbols bind nothing | the scrutinee, in the outer scope; each arm body, under its pattern scope |

**One enumeration (Principle 7).** Both walks call the expander's shared
predicates: `is_binding_form`, `params_scope`, `pattern_binders`,
`is_annotation_symbol` and `is_defmacro_head`. Adding a binding form updates
both walks at once.

Other declaration forms (`deftype`, `deftrait`, `mod`, `platform`, `import`,
`export`) are walked as ordinary children. Their binder rules are enforced
earlier, and they carry no value-level binder that this pass could
mis-qualify.

### 2.4 Quote shield

A symbol inside quoted data is not a reference. Qualifying `'(name)` would
change a runtime value. The walk classifies quote heads through the shared
`cranelisp_types::quote_head`, the classifier the expander and the frontend fold
also use (`int.md` §6.6).

- **`quote`** is held fully verbatim, with no descent.
- **`quasiquote`** is held verbatim except the body of a live `unquote` or
  `unquote-splicing`, which is ordinary expression position and is re-entered
  under the enclosing scope. Nesting depth is tracked exactly as the expander's
  `shield_qq` tracks it, so an unquote under a nested quasiquote is not live.

### 2.5 `defn` self-name

The body scope of `defn` includes the function's own name. A recursive
self-call in a first definition is otherwise mis-qualified to a colliding
defining-module symbol, because the current module does not yet provide the
name. The expander's `defn` scope has the same shape.

### 2.6 `defmacro` shield

A macro-emitted `(defmacro name …)` has the same binder slots as `defn`.
`qualify_scoped` routes a `defmacro`/`defmacro-` head to the `defn` handling:

- the head, the name and each parameter bracket are held verbatim;
- only clause bodies are qualified.

`defmacro` stays out of `is_binding_form`, because that predicate gates the
expander's binding arms.

### 2.7 Caller text is never qualified

**Status: built in S125 Phase 6b; uncommitted.** It repairs
Defect A ([evidence delta §30.2](../../tests/plan/s125-evidence-delta.md#302-the-replay-intake)).

**The defect.** A macro's output mixes two kinds of text:

- the macro's own text, such as the template of `` `(add-i64 ~x 1) ``;
- the caller's arguments that it passes through, such as `x` in
  `(defmacro pass [x] x)`.

Spans do not cross the marshal boundary: each returned node gets a fresh
synthetic span. Without provenance, the walk would see one undifferentiated
tree, and `(pass (add-i64 1 2))` from a caller that never imported `add-i64`
would come back as `(primitives/add-i64 1 2)` and evaluate.
Spec §8.6.1 says a bare name resolves through the current module's scope.
§9.3.4 extends that only to references the expansion introduces, and the
caller's argument is not one.

**The rule.** An output symbol is **caller text** when its name string is the
very runtime string the marshaller allocated for one of the call's argument
symbols. The walk holds caller text verbatim: it stays bare and resolves in the
caller's module, exactly as if the caller had written it outside the macro.
Every other symbol is the macro's text, and §2.1 applies to it unchanged.

- **Identity, not spelling.** A symbol is the caller's only if the macro passed
  the caller's own symbol through. That holds when it returns the argument
  (`x`), splices it (`~x`, `~@body`), or rebuilds the node around the same
  string (`(match x [(SexpSym s) (SexpSym s)])`). A string the macro
  constructs is the macro's, even when its spelling equals an argument's, for
  example the `case` macro's `(SexpSym "let")` (spec §9.8.2) or a name derived
  with `str`. Comparing spellings could not separate `` `(add-i64 ~x 1) ``
  from an argument `(add-i64 1 2)`, so spelling is not used.
- **The identity is held, so it cannot be reused.** For the extent of one
  `invoke_clause`, the host holds one counted reference on each argument
  symbol's string. A held string can be neither freed nor rewritten in place,
  because its count is never one. Its address therefore names it alone, even
  while other threads allocate. Without the held reference, a freed argument
  string's address could be reused by a template string, which would then be
  read as caller text. The cost is one increment and one decrement per
  argument symbol.
- **Where the provenance travels.** The unmarshal walk also assigns the
  synthetic spans. It collects the span of each caller-text symbol, and
  `qualify_expansion` receives that set beside `shadows`. Then the host
  releases the held strings, on every return path of `invoke_clause`.
- **Nested expansion needs no special case.** Re-expansion marshals afresh,
  so an inner macro of the same home module sees the outer macro's output as
  its own arguments. Caller text stays bare through any depth. The outer
  template's symbols are already qualified, or are left bare by §2.1.
- **Unchanged:** the "current module provides it" skip, which keeps spec §9.8's
  capture of template names; binders, the quote shield and the `defmacro`
  shield; `/expand`, which walks the same path; and S125-Q4's visibility
  check, which applies to the qualified references that remain.
- **Ownership.** The held reference is a real reference with a named holder,
  released exactly once, so [macro-turn ownership](macro-turn-ownership.md)
  Rules 1 and 2 admit it (see Rule 2's provenance exception). Strings have no
  children, so it cannot recreate the 0638 asymmetry.

**Grades.**

| Property | Grade |
|---|---|
| Caller text is never qualified | *Structural* while the reference is held: a held string's address names only that string. *Measured* by E1–E3 |
| The macro's own references are still qualified, including one spelled like an argument | *Measured* by E2 and E4, and T-ARG-SCOPE's template control |
| Caller text stays bare through a nested home-module macro | *Measured* by E5 |
| The held references are released exactly once | *Measured* by E6, together with the drop bomb at this seam (macro-turn ownership D3) and `tests/macro_turn_marshal_leak_0889.rs` |
| Compiled code never copies a string when it moves it into a `Sexp` field | *Asserted, with a named falsifier*: E3 fails, because a rebuilt `(SexpSym s)` is read as the macro's text |

**Risk.** A library or the exemplar may rely on the defect, as two replay
demos did (§30.2). They then gain an "undefined variable" error at a name they
never imported. `qa`'s full run, with the stdlib conformance, exemplar and
`user_samples` cells, is the measurement.

## 3. Evidence

*Historical.* Pure unit cells of the former `qualify.rs`, deleted with it;
the binder-model cells continue as `src/expander/template_scope.rs`'s
tests:

- `qualify_skips_value_binders_and_local_reads`;
- `qualify_skips_let_and_match_binders`;
- `qualify_holds_quoted_datum_verbatim`;
- `qualify_quasiquote_holds_template_but_qualifies_live_unquote`;
- `qualify_quasiquote_nested_unquote_is_not_live`;
- `qualify_holds_defmacro_name_and_params_verbatim`.

§2.7 is owed these unit cells by `dev`(`src/`), each observed RED where
marked before the change. E1, E2, E4 and E5 expand through a test session
whose home module imports `add-i64` while the caller does not, through
`expand_form_sexp` as the expander's tests do:

- **E1 (RED).** `(pass (add-i64 1 2))` expands to `(add-i64 1 2)`, bare.
- **E2 (RED), the discriminating cell.** `inc`, with template
  `` `(add-i64 ~x 1) ``, applied to `(add-i64 1 2)` expands to
  `(primitives/add-i64 (add-i64 1 2) 1)`. A repair that stops qualifying
  fails its outer head, and today's walk fails its inner one.
- **E3 (RED).** A clause that rebuilds `(SexpSym s)` around an argument's
  string yields a bare symbol.
- **E4.** A clause that constructs `(SexpSym "add-i64")` while the caller's
  argument also spells `add-i64` yields `primitives/add-i64` for the
  constructed one, and leaves the argument bare.
- **E5 (RED).** An outer macro passes its argument to an inner macro of the
  same home module. The argument stays bare, and the inner template's
  reference is qualified.
- **E6.** A marshal unit row: after one turn, each argument symbol string's
  count is back to its value before the turn, on both the success path and
  the invalid-result path.

T-ARG-SCOPE (`tests/spec_09_macros.rs`, by `test`) carries the end-to-end
refusal and its controls.

`tests/qualified_binder_expansion_0670.rs` carries the end-to-end positives,
where a collision under a macro compiles, and the user-written qualified-binder
negatives.

## 4. Invariant for the frontend

No binder position in this pass's output carries a `/`, so any qualified binder
the frontend sees is user-authored. The frontend's value-level
qualified-binder reject depends on this: were int to emit one, valid programs
would be rejected. `design/arch/bounded-contexts.md` §6 records the invariant.

## 5. Row MH-1: a template's references bind where the macro is defined

**Status: designed 2026-12-14 (S130 Phase 3), revised the same day to the
typed carrier; not built.** When it lands it retires this document's
rewrite: §2.1's rule, §2.7's "current module provides it" skip and
`qualify_free_symbol` go, and the walk of §2.2 to §2.6 survives as the
binder model of §5.4. Until then §2 and §3 describe source. Authority: the
user's rulings "Q57. B" ([language §9.8](../../spec/09-macros.md#98-hygiene),
§9.3.4, §9.3.6, §9.4.2) and "B" on the carrier; `arch`'s
[row MH-1](../arch/interfaces.md#a-macro-templates-references-row-mh-1),
with `ModuleReference::Resolved` in row MP-1c, and
[S130 review §3.11](../../sprints/s130-architecture-review.md#311-row-mh-1-a-macro-templates-references).
Source readings were made 2026-12-14 by opening the file named.

**The binary's part, in one line.** The binary no longer resolves or
rewrites a template's names. It says *where* each symbol is read, by the
scope on `Sexp::Symbol`, and typecheck reads it there. Typecheck, the
frontend and the backend own their halves of the row.

### 5.1 Scopes at the boundary

`Sexp::Symbol(String, Span, ReferenceScope)`. `Enclosing` is every symbol
the reader produces and everything the binary synthesises; `Module(m)` is
written by the binary in exactly one place, §5.2, and cleared in one, §5.4. Every other site carries a symbol's scope unchanged.

**The binary's construction sites** (about ninety outside tests, most in
`src/expander.rs`, `src/marshal.rs`, `src/pretty.rs`, `src/save.rs`,
`src/process_form/dependency.rs` and `src/eval.rs`) fall into three
classes. `dev` names each site's class as the removed field stops it
compiling:

| Class | Scope it names |
|---|---|
| Matches a symbol (a head test, a binder scan, a printer) | ignores it (`_`) |
| Rebuilds a node from an existing symbol (the walks of §2, `begin` flattening, a quote shield) | the symbol's own |
| Synthesises a new symbol (desugaring, a regenerated form, a REPL helper form, a test-runner form) | `Enclosing` |

Only the unmarshal of a clause's result (§5.2) writes `Module`. A
synthesised symbol that names a definition the user cannot see is a
compiler fact, not a template's, so `Enclosing` is right for it.

### 5.2 Stamping as an expansion returns

`marshal::take_clause_result`, the executor's read-back of a clause's result,
writes each symbol's scope as it reads it:

- **An argument's own symbol** (the held string of §2.7) comes back with the
  scope its argument symbol went in with. `HeldSymbolNames` records each
  held string's scope at marshal time, and the unmarshal walk takes it where
  it now records the span in `caller_text`. So a caller's argument stays
  `Enclosing`, and a template symbol passed through an inner macro keeps
  `Module(its defining module)`.
- **Every other symbol** carries `Module(defining module)`, the module of
  the macro being invoked, for every macro, the current module's included:
  a same-module macro's names must not be captured by a caller's local
  either (§9.8).
- **Its expansion.** Each invocation takes an id from a counter on the
  walk, recorded beside the span in a map from span to expansion id that
  rides on `scheduler::OriginatedForm`, so a yielded continuation keeps it.
  It is never persisted: §5.4 consumes it before a form is kept.

`caller_text` survives only as the held-string identity that decides which
symbols are an argument's; it no longer decides what is qualified.

### 5.3 Heads during re-expansion

A macro head is the one name the binary resolves, because it must recognise
the call before making it.

- `SymbolTableMacroResolver::recognize` reads the head symbol's scope.
  `Enclosing` is today's query. `Module(m)` asks `resolve_macro_head` over
  `m`'s committed scope, with `m`'s prelude bit and the qualifier walk from
  `m` (row MP-1d: `super` reads against `m`, and its `None` is
  `NoParentModule` at expansion).
- **Access from the caller** (§9.3.4): the answer's home is judged from the
  module being compiled, as typecheck judges a scoped reference, by
  `exposed_terminals` at the answer's home. A private macro outside its
  subtree is refused at expansion, as today.
- **The other qualifier scans read a symbol's scope.** Each caller of the
  alias walk in int §6.9.2's table that reads a symbol of a form passes the
  symbol's module as referring for `Module(m)`, and the module being
  compiled for `Enclosing`: the macro-head load, `qualified_references`,
  `qualified_modules` and the static closure's walk. `is_written_as`
  matches a gap against the scope's reading. `resolve_symbol_arg` reads
  typed text and is `Enclosing`.
- **A local shields a head only if it binds it** (decided 2026-12-16; §5
  was silent, and the build shields by spelling). `expand_scoped`
  (`src/expander.rs`) skips recognition for a head whose spelling any
  enclosing binder holds. For an `Enclosing` head that is right. For a
  `Module` head it is not: language §9.8 forbids a same-spelled caller
  local to capture a template reference, and a head is one, so a caller's
  `(let [helper 1] (h/outer))` whose output calls `h`'s macro `helper`
  would read `helper` as the caller's local. The rule is §5.4 rule 1's,
  applied at recognition: the expander's lexical scope records each
  binder's expansion id (`None` for a binder no template wrote), the shape
  `template_scope`'s `Scope` already has, and a `Module` head is shielded
  only by a binder of its own expansion; an `Enclosing` head by any binder,
  as now. One binder model serves both walks (Principle 7). Rows: the
  caller-local case expands `h`'s macro; a template's own
  `(let [helper 1] (helper))` calls the local and expands nothing; a
  caller-written `(let [m 1] (m))` with `m` a macro still calls the local.
  Detection proof: with the spelling shield restored, the first row reads
  the local.

### 5.4 The fixed-point pass

`FormWalk::keep` (`src/process_form/form_walk.rs`) receives each fully
expanded form. A written form that no macro produced is passed and built
there, as now. A form of a macro call's output is held until its group is
fully expanded (§5.7), and the pass runs over the group then. The pass,
private to the binary, returns two kinds of template symbol to `Enclosing`;
it resolves nothing.

1. **Bound by its own expansion.** A `Module` symbol that a binder of the
   *same expansion* binds: a `let` name, a parameter, a `match` variable, a
   `defn`'s own name in its body. The pass walks the form with §2's binder
   model (`is_binding_form`, `params_scope`, `pattern_binders`,
   `is_defmacro_head`, the quote shield), keeping for each bound name the
   expansion id of its binder. A symbol bound by a binder of another
   expansion, or by the caller's, is left `Module`: it is free in its
   template, and a scoped reference is bound by no local (§9.8, §4.3
   lexical scope).
2. **Declared by its group.** A `Module` symbol whose name a form of the
   same *group* declares: a `defn`, `defn-`, `defmacro` or `defmacro-`
   name, a `deftype` with its constructors and fields, a `deftrait` with
   its methods. The group is the written call and everything its output
   yields, through emitted calls at any depth (§5.7), so ownership is the
   group's, not the declaring symbol's expansion: in J11's shape, a
   reference `mk`'s template writes to `b`, which an inner macro `defb`
   declares by spelling `b` in its own template, returns to `Enclosing`.
   That is language §9.8's "references bound by those introductions": the
   introductions are the expanded code's, whichever of its macros wrote
   them. The declared set is gathered from every fully expanded form of the
   group (*revised 2026-12-15 on `review`'s census finding 3*; the earlier
   text left "the same expansion" and "the group" both standing).

   *Binders, rule 1's, are found through the shared parameter reader*,
   which must unwrap every annotation layer: today `param_binders`
   (`src/expander.rs`) unwraps one, so `[:Tr :Tr2 t]` misses `t`. B fixes
   it there, for the expander, the census and this pass at once.

Binder and declaration slots themselves carry whatever scope; the frontend
ignores a scope there, as it does on a syntax head or a type variable, so
the pass need not clear them. `/expand` runs the same pass on its result.

**Binding identity survives until the fixed point** (decided 2026-12-16 on
`review`'s Wave 3e finding 2). The build runs the pass early as well,
before each emitted form of an open group expands
(`src/process_form/form_walk.rs`, `step`), so that a head naming a macro
the group checkpointed reads as the group's (§5.10). That early run also
applies rule 1, and rule 1's binder writes `Enclosing` on the binder and
then reads a binder's expansion *from its scope*
(`src/expander/template_scope.rs`, `bind`). So an outer template's
`(let [x 7] (unwrap 'x))`, with `unwrap` returning its quoted argument,
loses `x`: the early pass clears the binder, the quote shields the
reference, `unwrap` returns the reference unquoted and still stamped with
the outer expansion, and the final pass finds its binder with no
expansion and leaves it `Module(h)`, so it reads `h/x`. `/expand` runs no
early pass and answers 7, so the two disagree.

- **A binder's expansion is read from the id map, never from its scope.**
  The map (§5.2, on `OpenEntry`) records each template-written symbol's
  expansion by span when it is stamped, and no pass removes an entry. A
  binder with an entry binds for that expansion whatever its current
  scope; a binder without one is the caller's. So clearing a binder's
  scope early can no longer erase what binds it.
- **The early run applies rule 2 for checkpointed macros only.** Before an
  emitted form expands, the only fact the walk needs early is "this head
  names a macro the group has published" (§5.10). Rule 1 and the rest of
  rule 2 run once, at the fixed point, at the group's release (§5.7), and
  in `/expand`'s pass, so the compile and `/expand` decide every symbol
  from the same settled form ([Principle 26](../arch/principles/26-record-from-settled-state.md)).
  A head's recognition under a local follows §5.3's rule, which reads the
  same id map.
- **Rows** (`src/expander/template_scope.rs` tests and the walk's):
  `review`'s `unwrap` case compiles to 7, and `/expand` shows `x` unqualified
  in both runs; a template binder cleared early still binds its own
  expansion's reference at release; a caller binder of the same spelling
  still binds nothing scoped. Detection proof: with `bind` reading the
  scope again, the `unwrap` row reads `h/x`.

**The binding surface, from one enumeration** (decided 2026-12-16 on
`review`'s Wave 3e finding 4). The pass recognises `defn`, `defmacro`,
`let`, `fn` and `match`, and walks everything else generically, so a
template's `(deftrait T (identity [x] :self x))` leaves the default body's
`x` scoped to the macro's module. Every value-level binder the language
defines must be one case of one shared enumeration, which the expander's
lexical scope (§5.3), this pass and any later walk all call
(Principle 7), in `src/expander.rs` beside `param_binders` and
`pattern_binder_symbols`:

| Form (language section) | Binders | Scope they bind |
|---|---|---|
| `defn`, `defn-` (§5.1), one signature | the name; each parameter, under every annotation layer | the body |
| `defn`, `defn-`, several signatures (§5.1.2) | the name; each variant's parameters | that variant's body |
| `defmacro`, `defmacro-` (§9.2), each clause (§9.2.6) | the name; each parameter, `&` rest and bracket destructuring (§9.2.7) | that clause's body |
| `fn`, `lambda` (§4.5) | each parameter, under every annotation layer | the body |
| `let` (§4.3) | each binding name, in order | each later value, and the body |
| `match` (§4.8) | each pattern variable: a bare lowercase symbol, a constructor pattern's argument symbols at any nesting depth; not `_`, not a constructor | that arm's body |
| `deftrait`, `deftrait-` (§5.3, §7.1.5), each method | the method's parameters | its default body, when it has one |
| `impl` (§5.4), each method, each signature | the method's parameters | that method's body |

  - The method names of a `deftrait` and the constructor and field names
    of a `deftype` are declarations, rule 2's, not binders. An `impl`'s
    method names name the trait's methods and are neither.
  - `par-let` and `anon-fn` are refused by the frontend and bind nothing.
    `const` and `def` are macros and bind through what they expand to.
  - **The frontend is the oracle.** Completeness is pinned by a row that
    builds, with the frontend, one form of each row above from a template
    and checks that every parameter, binding and pattern variable the
    built tree holds is a binder the enumeration reported. A form added to
    the language and missing from the enumeration fails that row.
  - **Rows:** `review`'s `deftrait` default body binds its `x`; an `impl`
    method's parameter, a multi-signature `defn`'s second variant, a
    `defmacro` clause's rest and destructured parameters, and a nested
    constructor pattern's variable each bind their template reference.
    Detection proof: with the `deftrait` row of the enumeration removed,
    the `deftrait` row fails, and the oracle row names the missing form.

### 5.5 A module-phase declaration in a macro's output is refused

**Withdrawn:** the earlier reading of an emitted specifier from its module.
`spec` finds a macro-emitted `import` or `export` forbidden: language §2.1
orders the module phase before every other form, and §8.12.1 admits no
module-phase form after it. `ModuleReference::Resolved` is withdrawn with
it (row MP-1c). So no template specifier is ever read.

**What happens today** (read in source; `arch` probed it at the checkpoint
build). An emitted `import`, `export`, `mod` or `platform` is refused only
by accident. `FormWalk::dissolves` (`src/process_form/form_walk.rs`) peels
module-phase forms only when they are written, so an emitted one walks on
as an ordinary form and fails in the build: at the prompt as
`undefined variable: import`, in a file as "a top-level expression is
admitted only at the REPL". The deliberate refusal exists for a written
`begin` alone, in `src/process_form.rs::begin_members`, and it matches only
a declaration that `classify_form` parses, so a malformed one inside a
written `begin` slips through to the same accident.

**The rule.** A form of a macro's output whose head is `import`, `export`,
`mod`, `mod-` or `platform` is refused, alone or as a member of an emitted
`begin` at any depth.

- **One predicate.** `module_phase_head(&Sexp) -> bool`, private to the
  binary beside `classify_form` in `src/process_form/form_dispatch.rs`,
  tests the head symbol's spelling and ignores its scope. `classify_form`
  already spells those heads; the predicate is their one list, and
  `classify_form` dispatches after it. `begin_members` uses it too, so a
  malformed declaration in a written `begin` is refused for the right
  reason.
- **Where: on the clause's own output, before any rewrite** (revised
  2026-12-15 on `review`'s finding, below). `expander::invoke_recognized`
  scans the unmarshalled result, `expansion.sexp`, before any later walk
  (when written, before the now-deleted rewrite): the result itself, and
  the members of
  a `begin` at any depth, recognised by the bare spelling `begin` as
  `cranelisp_frontend::flatten_begin` recognises it. The first member the
  predicate holds is the finding, a clone of that member as the clause
  wrote it. `invoke_recognized` returns it beside the output, and
  `OneStep::Call` carries it to `FormWalk::splice`, which refuses from it
  before anything is queued; `splice` no longer scans the rewritten
  output. Every macro's output passes through `invoke_recognized`, so an
  inner macro that emits a declaration is refused at its own call.
- **The refusal.** `RefusalKind::Cluster`, as `begin_members`' is, so no
  definition of the turn's cluster publishes. It is a located error at the
  written call (`form.authored`), worded: a module-phase declaration
  (naming it) may not appear in the output of macro `module/name`;
  module-phase declarations precede the module's other forms (language
  §2.1, §8.12.1). Nothing the call emitted is built.
- **A call expanded by `expand_scoped`** (a nested call in expression
  position, and every call `/expand` makes) whose output holds a finding is
  refused with
  the same message at its call span: there it can be no declaration, and
  the rewrite would otherwise turn it into an ordinary call. A
  declaration-shaped form deeper inside an expression, such as
  `(f (import …))` in the output, is not scanned; it fails as the same text
  written by hand does.
- **`/expand`** expands through `expand_sexp_recursive`
  (`src/repl/commands.rs::expand_form_sexp`), so it reports the same
  refusal the turn would, in place of output.

**Placement against today's rewrite.** `review` (Wave 3a) traced that the
landed check, in `FormWalk::splice`, read the output after
`invoke_recognized` had qualified it. With `h.cl` holding
`(defn import [x] x)` and `(defmacro mm [] '(import 7))`, a caller's
`(h/mm)` reached `splice` as `(h/import 7)`, which the predicate does not
hold, and built as an ordinary call. Read in source 2026-12-15:
`qualify_free_symbol` writes `h/import` because the defining table has
`import` and the caller does not.

- **Why before the rewrite, not inside it.** The rewrite cannot tell
  emitted syntax from a reference; only the clause's own output can. Read
  there, `import` is the spelling the clause wrote, whatever the rewrite
  later makes of it, and a template that wrote `h/import` itself is read as
  `h/import`, which the predicate does not hold: the author's qualified
  call stays an ordinary call. Holding the five heads verbatim inside
  `qualify_scoped` instead would repair this case but tie the refusal to
  the rewrite's rules, which §5.6 removes.
- **The same site after stamping.** Under row MH-1 the rewrite goes and
  `expansion.sexp` is the output; the scan does not move.
- **The case needs a forbidden definition.** The bypass is reachable only
  because `h` defines `import`, which language §2.9 forbids for every
  reserved word. The frontend rejects only `trace`
  (`RESERVED_BINDER_NAMES` in `crates/cranelisp-frontend/src/ast_builder.rs`),
  and §2.9's coverage note records the other words as unevidenced. Were
  the frontend to enforce §2.9, `h` would not compile and the case would be
  unreachable; that is a second guard, not a substitute, and it is
  `spec`'s and the frontend's (§5.12).
- **A related reading for `review`.** `splice` also flattens the rewritten
  output, so a defining module that defines `begin`, which §2.9 does not
  reserve, would turn an emitted `(begin …)` into `(h/begin …)` and the
  group's members would not be split. Not traced to a program; recorded.

**Independent of the carrier.** The refusal reads only a head's spelling,
so it does not wait on stamping. It can land before the census and stands
if the gate of §5.8 leaves the carrier unwritten. `arch`'s build order
places it in step 5; this design asks only that it not be held back with
stamping (§5.12).

### 5.6 What leaves

- The former `qualify.rs` rewrite, deleted in Wave 3e: `qualify_free_symbol`,
  its lookup of the defining table, the caller-preference branch, the `/`
  skip and the fall-through. The binder walk stays, as §5.4's pass in
  `src/expander/template_scope.rs`.
- The read-back of the earlier revision: no path is written, so none is
  read back.
- The emitted-specifier reading of the earlier revision, and
  `ModuleReference::Resolved` with it (§5.5).
- The capture refusal of the earlier revision, withdrawn: `spec` reads
  §9.8 and §4.3 as ordinary lexical scope.
- The binary's syntax predicate (row MH-1a, withdrawn): every template
  symbol is scoped, and the frontend ignores a scope on a head it reads as
  syntax.
- Type-level names need no walk: the scope rides `TypeRef` and `TraitRef`,
  which typecheck reads (`arch`'s *Closed*).

### 5.7 The hold: a group is passed once it is fully expanded

**Ruled** "build the hold" (user, 2026-12-15, J11 in the
[S130 plan](../../sprints/archive/sprint-130.md)). It is part of change-set B
unconditionally.

**The case it closes.** A template's reference to a name that an *inner
macro* of the same output declares, where the referring form is expanded
before the declaring one. Passed form by form, the reference would still be
`Module` when its form is built, and typecheck would refuse it as absent
from the defining module.

**The group** is the open entry: a written macro call and every form its
output yields, through emitted calls at any depth, up to its `EntryEnd`
(`FormWalk::splice` opens it; an emitted call's output joins it). A written
form that no macro produced has no group and is passed and built at `keep`
as today.

**The mechanism**, in `src/process_form/form_walk.rs`:

1. **Hold.** `keep`, for a form whose entry is open, does not pass, build
   or discover it. It appends the form, with its `Recognised` facts, to the
   open entry's held list, in the order the walk reached it.
2. **Checkpoints stay in place.** An emitted `defmacro` is checkpointed when
   the walk reaches it (`FormWalk::checkpoint`), because later forms of the
   group expand against it (language §9.3.4, §9.12.1). It is passed then,
   against the declarations of the held forms so far; a macro body names no
   same-module non-macro definition, so a later sibling's declaration is
   none of its concern.
3. **Release at `EntryEnd`.** `end_entry` gathers the declared set from
   every held form, runs §5.4's pass over each, then builds, discovers and
   defines each in held order, exactly as `keep` does today one form at a
   time, and then settles the entry. The build order of the group's forms
   is their source order, as before; only the point at which it happens
   moves to the group's end.
4. **A yield inside the group.** `FormWalk::remaining` puts the held forms
   back first, as expanded forms. They are expanded and they precede every
   form still to walk, so the continuation's invariant holds. On resume,
   `rebuild` holds a form the open entry carries (`Open::carries`) instead
   of building it, so the pass runs once, at `EntryEnd`, over the whole
   group. A held form is never expanded again.
   - **A checkpoint's position survives the yield** (fix shape confirmed
     2026-12-16 on `review`'s Wave 3e finding 3). Today every halt records
     the pending checkpoints at the current kept-form count
     (`FormWalk::run`, `record_checkpoints(target, usize::MAX)`), before
     the held forms are kept, so after a yield a checkpoint that followed
     a held form records position 0, and a later stop at that form's
     position keeps it, where an unyielded walk withdraws it. The shape:
     a *yield* records nothing; each pending checkpoint, with its
     `held_before` index, rides the continuation with the open entry, and
     is recorded at the group's release interleaved with the held forms as
     they are kept, which is the position an unyielded walk gives it. A
     *refusal* records as today, since a refused group keeps none of its
     forms. Row: `review`'s extension of the `mk15` case, an unloaded
     qualified macro call after `z15` so the walk yields, then an earlier
     held expression that fails: `z15` is withdrawn, as without the
     yield. Detection proof: with the yield recording again, the row keeps
     `z15`.
5. **A refusal inside the group** (an expansion error, a checkpoint's, or a
   build error at release) takes the rule it takes today
   ([load drive §2.3](s127-module-load-drive.md#23-a-failed-ancestor-fails-the-attempt)).
   A group is one written member, so refusing it before its release builds
   nothing of it, which is what a member refusal already discards. A load
   the release's discovery needs is met by the policy, as `keep`'s
   discovery meets it now.

**What it costs.** The held forms of one written call are in memory until
its end, which they already are as the walk's items. Discovery for a group
moves to its end, so a load a template reference needs starts after the
group expands rather than after its first form.

**Census counter C7** stays as a measurement only: it counts, in change-set
A, the references the hold changes from a refusal to an acceptance. It is
not a gate condition.

### 5.8 The census, and the gate on stamping

**The gate** (`arch`'s row MH-1, *The gate on step 5*). Change-set B, which
stamps, lands only when:

- typecheck's and the backend's rows of the migration are green, each with
  its detection proof;
- `qa`'s cells for a template name under a same-spelled caller local
  balance the heap on a build that stamps; and
- the census below is at zero or its counted macros are respelled in B.

If any fails, S130 closes with the carrier in source and unwritten: no
symbol carries `Module`, the former `qualify.rs` rewrite of §2 is kept, change-set
A's instrument is removed, and the alias, candidate and type-position cases
return to the user as open. §5.5's refusal lands either way.


**Change-set A** measures with no change of behaviour: §5.2's stamping and
§5.4's pass are computed into a side map from span to scope, consulted by
the census only, while the forms still carry today's rewrite. **Change-set
B** puts the scope on `Sexp::Symbol` (the binary's step of the migration),
removes the rewrite and the instrument, and respells every counted macro.

- **Sink.** `CRANELISP_TEMPLATE_CENSUS=<file>`: one JSON line per record,
  with the macro, its defining module, the caller module, the name, the
  counter, the call location and the process's arguments.
- **A run is complete only if every process says so** (revised 2026-12-15
  on `review`'s finding 4). Each process writes a header line when it
  starts and a footer with its record count when it exits normally. A
  write that fails sets the process's census as failed, reports it once on
  stderr, and suppresses the footer. The census's reading counts a process
  only when its header has a footer whose count equals its records; any
  other process is named *incomplete*, as a test that clears the
  environment is named *uncounted*. A zero is reported only over complete
  processes, so a lost write can never read as a zero.
- **What must be observed for G-3 to be sound** (revised 2026-12-15 on
  `review`'s findings 1 and 2). The gate protects against a template name
  that B would read at its defining module and that module lacks. So the
  census must observe **every symbol B stamps `Module` that some reader
  resolves**, at the point where today's reading happens, not only what
  survives to the fully expanded form:
  1. *Reference positions of the fully expanded form*, as built
     (`FormWalk::keep`): each symbol left `Module` after §5.4, in any
     position the frontend reads as a value reference, including a
     pattern's constructor.
  2. *Macro heads consumed by expansion.* A template-written head is
     recognised and replaced before the form is fully expanded, so `keep`
     never sees it. The census observes it at recognition
     (`SymbolTableMacroResolver::recognize`): for a head whose stamp is a
     template's, it records the defining module's answer through
     `resolve_macro_head` beside today's recognition. C1 when the defining
     module resolves no macro and today recognised one; C2 when the two
     answers differ, a macro against a function included. In `review`'s
     example, `h`'s `(defmacro outer [] '(helper))` with `helper` a macro
     of the caller only, the head `helper` is C1.
  3. *Type positions, classified by the frontend itself* (revised again
     2026-12-15 on `review`'s session 5c13e6d8). Under the carrier a type
     or trait reference (`TypeRef`, `TraitRef`) carries its symbol's scope,
     so B changes that lookup too; §5.6's "type-level names need no walk" is
     true of B's stamping, not of what B changes. A spelling test cannot
     say which symbols those are: the frontend
     (`crates/cranelisp-frontend/src/ast_builder.rs`) reads a symbol in a
     type position as `self`, as a named type when it is uppercase *or
     qualified* (`names_a_type`, so `m/x` is a type), and otherwise as a
     type variable (`build_type_expr`); and it reads every symbol but
     `self` in a bound's place as a trait (`bound_from_annotation`: each
     element of a stacked run, a bound type variable's run, an impl
     target's constraint), lowercase included, because a renamed import
     may bind a trait to any bare name. The earlier rule, "uppercase names
     only", missed both the qualified lowercase type and the lowercase
     trait alias, so a template `(fn [:tr :Tr2 x] x)` whose `tr` only the
     caller imports would have recorded nothing.

     **The rule: the census asks the frontend.** For each kept form it
     makes a census-only copy whose symbols carry the scopes in the side
     map (the `Sexp::Symbol` scope field exists since the types step),
     builds it with the frontend's ordinary builder, as B's reader will,
     and visits every reference node the builder produced whose scope is
     `Module`: each `TypeRef`, `TraitRef` and `Expr::Var`, through every
     node kind. Type variables and `self` are not reference nodes, so they
     are never visited; no spelling test remains in the census. Each
     visited reference is resolved at its scope's module and, as today, at
     the caller. The copy is dropped; the kept form is unchanged, so
     change-set A still changes no behaviour. A form the builder refuses is
     recorded as *unbuilt* with its call location, not skipped, since B
     would refuse it too. The visitor is the census's; its completeness is
     pinned by a row that builds one form holding every node kind that
     carries a reference and expects each to be visited.

     This subsumes item 1's position test for the kept form: the frontend
     decides what is a value reference too.
  4. *Classification order.* A symbol declared by its group (§5.4 rule 2)
     is C7, not C1, whichever of the group's macros declared it; C7 stays a
     measurement, since the hold is in B.

  The census's reading still drops the words of language §2.9 by name.

  | | Counts a scoped symbol that |
  |---|---|
  | C1 | the defining module does not resolve, at any observed position (value, consumed head, type); split by whether the caller's scope does |
  | C2 | the defining module resolves to a declaration other than the caller's answer, at any observed position |
  | C7 | names a declaration its own group makes, by any of its macros, in a later form, which the hold accepts (§5.7; measurement only) |
  | C9 | comes from a same-module macro and resolves differently from today |

  The earlier revision's C3 to C6 go with the read-back, the capture
  refusal and the type-level residual. C8 goes with the `_` skip: a scoped
  `_name` is an ordinary reference, counted under C1 or C2.
- **Runs.** The suite (`cargo nextest run --no-fail-fast`, with the stdlib
  conformance and `user_samples` cells), every example under `examples/`
  through its harness, and the exemplar, each with the sink set. A test
  that clears the environment is named as uncounted.
- **Detection proof**, in change-set A: one planted case per counter is
  counted once, and a conforming fixture (a template naming only what its
  module imports, used from a caller that defines the same names) records
  nothing. Both legs are module rows. The rows `review`'s findings add,
  each red against A as first built and green after:
  - *consumed head:* `review`'s `outer`/`helper` pair records C1 for
    `helper`; with `helper` also a macro of `h`, nothing; with `h`'s
    `helper` a function and the caller's a macro, C2;
  - *type positions:* a template `(fn [:T x] x)` with `T` the caller's only
    records C1 for `T`; the same under a parameter annotation, a `deftype`
    field, a `deftrait` signature and an `impl`'s trait and type, each
    once; `T` declared by both, differently, records C2; a type both
    modules see the same (`Int`) records nothing;
  - *lowercase trait alias:* a template `(fn [:tr :Tr2 x] x)` where only the
    caller imports a trait under the name `tr` records C1 for `tr` (a
    `TraitRef` in the stacked run); with `tr` also bound at the defining
    module to the same trait, nothing;
  - *qualified lowercase type:* a template annotation `:m/x`, which the
    frontend reads as a named type, records C1 when the defining module
    cannot resolve `m/x` and the caller can;
  - *type-variable control:* `(fn [:a x] x)`, `(fn [:self x] x)` inside an
    `impl`, and a lowercase single annotation the frontend reads as a type
    variable record nothing, because no reference node is built for them;
  - *visitor completeness:* one form holding every node kind that carries a
    `TypeRef`, `TraitRef` or `Expr::Var` has each visited once; a planted
    visitor that skips bounds turns the lowercase-alias row red;
  - *group ownership:* J11's shape, `mk` referring to `b` that inner `defb`
    declares in its own template, records C7 and not C1; the direct
    declaration control records C7 as before; a name no form of the group
    declares records C1;
  - *stacked annotations:* `(fn [:Tr :Tr2 t] t)` from a template records
    nothing for `t`;
  - *incomplete run:* a planted write failure after the header leaves the
    process without a footer, and the reading names it incomplete rather
    than counting a zero; without the plant, every process has a matching
    footer.
- **Gate.** B lands with C1 at zero after respelling, over complete
  processes only, and with no process incomplete or uncounted that the
  suite, the examples or the exemplar needs. C7 is not a gate
  condition: the hold is in B. C2 and C9 are the ruling's intended changes of meaning:
  each is listed, and a program that relied on the old one is respelled
  in B.

### 5.9 Evidence for `dev` (module rows) and `qa`

Module rows, beside the code named:

1. `src/marshal.rs`: a clause result's own symbols carry
   `Module(defining)`; an argument's symbol comes back with its argument's
   scope, `Enclosing` and `Module` both; a symbol the clause builds with an
   argument's spelling carries `Module`.
2. The same for a macro of the current module.
3. The §5.4 pass: a template `let` name and its reads return to
   `Enclosing`; a template read under a caller binder of its spelling stays
   `Module`; a caller body under a template binder stays `Enclosing`.
4. Two expansions of one macro, nested: the inner one's binder does not
   return the outer one's symbol.
5. A name declared by the group returns to `Enclosing`: directly, through
   an inner `def` taking the name as an argument, and through an inner
   macro that spells the name in its own template (J11's `defb`); quoted
   data is untouched. `[:Tr :Tr2 t]` binds `t`.
6. `recognize`: a scoped head resolves at its module; `super` in a
   top-level module is `NoParentModule`; a private head outside its subtree
   is refused.
7. The qualifier scans of §5.3 read `Module(m)` from `m`.
8. The emitted-declaration refusal:
   - `src/expander.rs`, `invoke_recognized`'s finding: for a foreign macro
     whose defining table holds `import`, a result `(import 7)` gives the
     finding `(import 7)` although the returned output reads
     `(h/import 7)`; a result `(h/import 7)` the clause wrote gives none;
     `(begin (begin (mod q)))` gives `(mod q)`; a caller's `(import x)`
     passed through as an argument gives it. Negative leg: `(f import)`,
     with `import` an argument symbol, gives none.
   - `src/process_form/form_walk.rs`: `splice` refuses from the finding for
     each of the four heads, alone and in a nested emitted `begin`, and
     builds nothing the call emitted; an inner macro's emission is refused
     at its call. The rows assert the error's location equals the written
     call's span (`form.authored.span()`), not only its text, after
     `review`'s advisory that the landed rows check the expansion text.
   - `src/expander.rs`: a call in expression position whose output is
     `(import 7)` is refused with the same message at its call span.
   - `src/process_form.rs`: a malformed `(import)` inside a written `begin`
     is refused by `begin_members`.
9. Census: the detection proof's two legs.
10. The hold, `src/process_form/form_walk.rs`: a template emitting
    `(begin (defn g [] x#) (def x# 1))`, where `def` is a macro, builds,
    and `x#` returns to `Enclosing` in both forms; the group's definitions are
    built in source order, after its last form expands.
11. The hold across a yield: a group interrupted by a load after its first
    form is held resumes with that form re-held, not rebuilt or
    re-expanded; the pass runs once, and the result equals an unyielded
    walk's.
12. The hold and a checkpoint: an emitted `defmacro` in the middle of a
    group is published when reached, and a later form of the group expands
    against it.
13. The hold and a refusal: an expansion error after a held form builds
    nothing of the group; a build error at release refuses with today's
    kind.
14. Negative leg: a written form with no macro call is built at `keep`, not
    held.

For `test`, the cross-module case (`qa` allocates): `h.cl` holds
`(defn import [x] x)` and `(defmacro mm [] '(import 7))`; a module and the
prompt each call `(h/mm)` and `(mm)` after `(import [h [mm]])`. Each is
refused with the module-phase message located at the call's line and
column. Control: `(defmacro mc [] '(h/import 7))` from the same `h`, called
at the prompt, answers 7. The fixture defines a reserved word; if the
frontend comes to enforce §2.9, the fixture's `h` stops compiling and the
case becomes that refusal.

For `qa`: J11's later-sibling case as an exit-bar cell, at the prompt and
in a file and across a yield; the emitted module-phase refusal at the prompt and in a file,
for each of the four heads, replacing today's two accidental messages;
`arch`'s cells (S130 review §3.11), in every mode and from a cache, plus a template symbol passed through an inner macro, a same-module
macro under a caller local, and the nested expansions of row 4.

### 5.10 What the build added, confirmed 2026-12-16

`dev`'s Wave 3e build made four choices §5 did not state. Each is read in
source and confirmed:

- **A macro the group checkpointed counts as declared before a later form
  of the group expands.** `pass_group` adds the entry's checkpointed names
  (`checkpointed_names`, `src/process_form/entry.rs`) to the group's
  declared set, and recognition reads them as `Enclosing`. Without it a
  group could not expand a macro it had just published: the head carries
  the template's module, which does not hold the macro, since the
  checkpoint publishes into the caller's module. It is §5.4 rule 2 for a
  `defmacro`, known at its checkpoint rather than at the group's release,
  and §9.3.4's definition-before-use holds, because only a checkpoint
  already reached is in the set.
- **A group's checkpoints are recorded for the turn in source order at its
  release.** Checkpoints publish in walk order, which is source order; the
  record is written when the hold releases the group (§5.7), so the turn's
  echo lists them in that order, and the stop rule (band §11) finds each
  checkpoint's position among the group's forms. Confirmed: it is the order
  the band's withdrawal reverses.
- **The census counts only heads still scoped `Module`.** A head the group
  returned to `Enclosing` (the first choice) is the caller's and no
  template reference, so counting it would have reported a false C1.
- **Expansion ids ride on `OpenEntry`.** The span map of §5.2 travels with
  the entry a continuation carries, the reach §5.2 asked of
  `OriginatedForm`. Confirmed.

### 5.11 The `/expand` display

REPL §11.1 governs it: a template reference is displayed as the full name
it resolves to at its module, and otherwise kept as written after a
`; read in module <module>` comment. §5 named no printer; `dev` built one,
`write_expansion` with `scoped_display_name` in `src/repl/commands.rs`.
**Revised 2026-12-16 on `review`'s Wave 3e finding 5: what is a reference
is decided by position, as the frontend decides it, not by spelling.** The
build qualifies quoted data, so a template's `(quote seven)` displays as
`(quote h/seven)`, and it keeps a global list of syntax spellings, so a
value reference named `begin` is never qualified.

The printer walks the form as §5.4's pass does and treats a `Module`
symbol by where it stands:

- **Quoted data is printed as written.** Under `quote`, and under
  `quasiquote` except a live unquote's body, no symbol is a reference
  (§2.4); the printer uses the same quote classifier (`quote_head`) and the
  same depth rule.
- **A syntax word is syntax only at the head of a list.** The frontend
  dispatches special forms and declarations by a list's head
  (`classify_head`, `build_list_expr`), so the printer keeps a head as
  written when it is one of those words: language §2.9's reserved words,
  `begin`, `lambda`, the quote family, `par-let` and `anon-fn`. The same
  word anywhere else is an ordinary symbol and takes the reference rule;
  the list stays a display aid that decides nothing a compile reads, pinned
  to §2.9 by a row.
- **Binders and declaration slots** are returned to `Enclosing` by the pass
  and print as written; `_` in a pattern is a binder slot.
- **Type positions** follow the frontend's reading (`build_type_expr`,
  `bound_from_annotation`): inside an annotation half, `self`, `Fn` at a
  type application's head, and a bare unqualified lowercase name in a
  single annotation print as written; a lowercase name in a stacked run is
  a trait reference.
- **Every other `Module` symbol is a reference:** one candidate at its
  module prints its full name, or the bare name for a root-module entry;
  none or several prints the comment, then the spelling.

**Rows:** §11.1's example prints `(h/seven)` and its `cond` example prints
`if` as written; a template's `(quote seven)` prints as written;
`(f begin)` with a function `begin` of `h` prints `(f h/begin)`, and
`(begin …)` at a head prints `begin`; `(fn [:a x] x)` and
`(fn [:self x] x)` print no comment; `:tr` in a stacked run prints the
trait's full name; a name with two candidates prints the comment.
Detection proofs: with the quote shield removed, the `quote` row shows
`h/seven`; with the syntax test made positionless again, the `(f begin)`
row shows `begin`; with the type-position reading removed, the `:a` row
shows a comment.

### 5.12 Returns

- **`spec`**, in progress: what `/expand` shows for a scoped symbol. The
  pass runs before `/expand` prints, so whatever is chosen is a printer
  decision in `src/pretty.rs`, with no change here.
- **`arch`:** residual 4 is closed by the hold (§5.7), inside `src/`,
  with no public line, as the row allows.
- **`spec` and the frontend:** language §2.9 forbids defining any reserved
  word, and the frontend rejects only `trace`; enforcing the rest would
  make §5.5's cross-module bypass unreachable (§5.5, *Placement*).
- **`arch`:** §5.5's refusal does not depend on stamping; this design lands
  it ahead of the census, and keeps it if the gate leaves the carrier
  unwritten.
- **`spec`:** whether language §8.6.5 already requires an ambiguous
  template name to be qualified. Under the carrier typecheck filters
  candidates as for any name, so the binary has no stake.

## 6. Row GM-1: a generated name belongs to its expansion

**Status: ruled and built 2026-12-22.** The user answered D to
[Q-0091](../../sprints/questions/ruled/Q-0091-one-generated-name-per-macro-call.md) and
[Q-0096](../../sprints/questions/ruled/Q-0096-a-symbol-shaped-like-a-generated-name.md).
This is the binary's half of
[the frontend's design](../frontend/quasiquote-fold.md#9-auto-gensym-names), against the
interface `arch` approved: rows
[GM-2](../arch/interfaces.md#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2) and
[ME-1](../arch/interfaces.md#the-macro-execution-trait-leaves-row-me-1).

**In one line.** The binary gives each macro invocation one string, `<digits>_<k>`, and
passes it to the clause as a second argument. The clause builds the final name,
`x__auto_<n>_<digits>_<k>`, and the binary reads nothing back.

### 6.1 The string

`ExpansionIds` (`src/expander/template_scope.rs`) makes it. Every macro output passes
`invoke_recognized` (`src/expander.rs`), which takes the next string there before it runs
the clause.

- **`digits`** are the first 12 hex digits of `hash_source` over the module's path, a
  separator no path holds, and the text of the written form. They are made at the form's
  first invocation and kept.
- **Where the written form is itself the macro call, its text is the `MacroCall`'s:** the
  canonical macro and its arguments. One value then decides both whether two calls are the
  same (language §9.6.1) and what they name. The first invocation says whether the form is
  the call: its span is then the form's own.
- **`k`** counts the form's invocations from 0, of any macro, whether or not it uses `x#`.

| The string must | Because |
|---|---|
| differ between two invocations in one written form | `k` is one count |
| be the same when a call is expanded again | the text is the same and `k` starts at 0. A step that yields puts the count back; a written form's ids are made new at each try |
| differ between written calls | the digits differ. Two equal calls in one module share it on purpose |
| let an identical call replace its definitions | the call itself is always invocation 0, and an inner call keeps its place while the macros do not change (§6.3) |

It also meets row GM-2's contract for its text: never empty, symbol characters only, and,
being hex digits, `_` and a number, starting with a letter or digit and never holding
`__auto_`.

The ids follow the form as before: they move into the `OpenEntry` of a written call and
serve every form of its output, and `/expand` walks each member of a `begin` as a written
form.

### 6.2 The clause's second argument

- **Type.** Every clause is `(Fn [(SList Sexp) String] Sexp)`. `macro_clause_scheme` says
  so once, and the check of a new clause and the restore gate both read it.
- **ABI.** `extern "C" fn(i64, i64) -> i64`, both arguments owned, as the one `MacroClauseAbi`
  variant, `SexpListAndIdentityToSexpI64V2`. The old variant's name is not reused.
- **Release.** `invoke_clause` allocates the string and transfers it at the call, as it does
  the argument list ([macro-turn Rule 3](macro-turn-ownership.md#rule-3--the-argument-tree-is-discharged-by-crossing-the-abi)).
  The clause releases it, used or not, because clause preparation already pins every
  parameter to owned (Rule 0). The host keeps no reference.
- **Caller text (§2.7) is not affected.** A built name is a new string, so its address is
  never that of a held argument name.

**The clause comes finished (row GM-2).** The checkpoint calls
`synthesize_macro_clause_defn` once for each clause with that clause's
`macro_clause_name`, and gets a lowered, built and named `Defn`, so a clause without its
key cannot be made. A clause is declared with both parameter names of its built form.

**One entry runs a clause (row ME-1).** `JitMacroExpander::invoke_expansion` takes the
string as a required argument. `MacroInvokeError` is a crate-private type of
`src/expander.rs`, and its text holds no span.

### 6.3 What a user sees

| Where | Change |
|---|---|
| `/expand`, `/list`, messages | `x__auto_0_08481e60e6bc_0` for `x__auto_1000222` in S129. `k` has gaps: a macro without `x#` takes a number |
| A macro that turns `x#` into a string, or joins text to it | the final name, with the text where the macro put it |
| A symbol a macro builds in the shape of the old mark | keeps its text |
| A saved file | no change: it holds the call as written |
| `/sig`, `/info`, `/list` on a macro | no change: they show the written parameters |

**`/expand` can show another name than the compile gives, in one case.** One call's output
defines a macro, uses it, and then makes another generated name. The compile publishes that
macro when it reaches it, so its call takes a number. `/expand` publishes nothing, so it
leaves that call as written, and each later name in the output has a lower `k`. The value
of the program is not affected. Observed by `review`, 2026-12-22; accepted.

**An identical call can be refused after one of its macros is redefined.** `k` moves when
the expansion makes another macro call before the one that defines the name:

```clojure
(defmacro id [x] x)
(defmacro d [v] `(defn foo# [] ~v))
(defmacro both [] '(d 1))
(both)                      ; d is invocation 1
(defmacro both [] '(begin (id (defn g [] 1)) (d 1)))
(both)                      ; d is invocation 2: refused, it would drop the first foo
```

Language §9.6.1 requires that refusal when a name is dropped, and an edit of the file with
a reload clears it. S129 accepts this program.

*Rejected: a count for each macro, with the macro in the hash.* It accepts the program
above. But two macros in one form would then be told apart by 48 bits of a hash, where the
failure is a silent capture. *Trigger to reopen:* a user who meets the refusal.

### 6.4 Size, order, rows and grade

Built 2026-12-22, in the order rows GM-2 and ME-1 and
[the frontend's steps](../frontend/quasiquote-fold.md#96-interface-order-rows-and-grade)
give: §6.6 and row ME-1 first, then the refusal of `x#`, then the substitution with §6.1
and §6.2 as one change-set.

| Row | Plant |
|---|---|
| AG3. For one form, three invocations of two macros give three strings with one set of digits and `k` 0, 1, 2; new ids for the same form give the same three | `k` not advanced |
| AG4. An emitted form whose step yields, after an invocation in it, then resumes: the names of a walk that does not yield | the count not put back |
| AG4b. A written call whose output holds two calls: two definitions, with the digits of the written call | the ids of an entry made new at each emitted form |
| AG7. `(mk 1)` and `(h/mk 1)` give equal strings; `(mk 2)`, `(mk 1)` in another module, and a form that only contains the call give others | the head's written text hashed; the module left out; every form treated as the call |
| AG8. `/expand` shows the names the compile gives, for a call, for a `defn` that holds one, and for each member of a `begin`. Not where the output uses a macro it defines (§6.3) | the `begin` walked as one form |
| AG10. A clause is declared under `macro_clause_name` with two parameters, in the frontend's names and order; the restore gate refuses a stored clause with one | the gate comparing the result type only |
| AG11. The program of §6.3 is refused by name, and with `both` unchanged `(both)` twice is accepted | `k` started from the last call's end |
| AG12. `entry_keys` gives `f` for `(defn f [] (keep ARG))`, for a `defn` of several variants, and the label for an `impl` with such a method, where ARG is each of `` `(a x#) `` and `(if 1 2)` | the body built |
| AG13. A `deftrait` whose default is `` (keep `(a x#)) `` is accepted, and its method gives the quoted data; one with a malformed signature or head is refused where it is today | the pre-check given the whole form; the pre-check left out |

The end-to-end evidence, and what covers a cache an older build wrote, are in evidence delta
[§13.215](../../tests/plan/s130-evidence-delta.md).

**Grade.** *Two invocations in one form never share a name,* and *no built text is renamed:*
**structural**. *Every invocation gets the string:* **structural**, since the clause cannot
be called without it. *Two written calls never share a definition's name:* **asserted**, by
48 bits of a hash. When two did meet, §9.6.1's guard would refuse the second. *Falsifier:* a
generated definition replaced by a call that is not its own.

### 6.5 A cache written before the change

- *A stored macro is refused whatever the schema number:* its clause has one parameter, and
  the restore gate compares the type.
- *A stored helper function that holds `x#` is not.* It has no clause, so only the schema
  number or the build id refuses it. S130's step from 44 to 50 covers it, as long as no
  commit holds 50 without this change; else the change steps to 51.

### 6.6 A form read before its macros are expanded

The frontend judges `x#` in the code that is left after macros expand. A macro call's
argument is data until then, so an `x#` in one is legal when the macro quotes it, drops it,
or puts it in a clause it writes. Three legal programs:

```clojure
(defmacro keep [e] `(quote ~e))
(defn f [] (keep `(a x#)))                 ; (f) is the quoted template
(deftrait T (m [self] (keep `(a x#))))     ; so is (m 1)
(defmacro mkmac [n body] `(defmacro ~n [] ~body))
(mkmac foo `(let [t# 5] t#))               ; (foo) is 5
```

The walk expands a form and then builds it, so it accepts all three. These readers meet the
form first:

| Reader | If it built the form as written |
|---|---|
| The pre-check of `deftype` and `deftrait` in `form_walk.rs` | the trait `T` above would be **refused** |
| `entry_keys` in `save.rs` | `f` above would get no key, without a message. When its module came from the cache, `/info` would omit its source, and a file that was deleted could not be written again: `no recorded source for f` |
| The index worker, and the agent's check of a proposed form | nothing is lost. Neither expands macros, so a form with a macro call already fails their type check (by reading) |

Before this change `entry_keys` had that fault for any argument that is not well formed as
code, such as `(defn f [] (drop-it (if 1 2)))` (EK1, repaired).

**The design: before expansion, a declaration is read without its bodies.** One function
beside `is_binder_rich_declaration` gives a copy of a form in which each child after a
parameter list, in the form itself or in a list directly inside it, is the literal `0`. That
covers a `defn` and its variants, the methods of an `impl`, and the signatures of a
`deftrait`; a `deftype` has nothing there. The pre-check and `entry_keys` build the copy.

- *Nothing is lost.* A key comes from the head alone, by the builder as now, so no second
  reading of names or `impl` heads is made. The pre-check guards binders and type syntax;
  the builder keeps a signature's last part unread, and the build after expansion judges
  every body.
- *What a user sees:* EK1 is repaired, and one kind of program is newly accepted: a
  `deftrait` default that passes a macro a template the frontend cannot lower, when the
  macro drops or quotes it. A `defn` was accepted there already. No accepted program is
  refused.
- *Rejected: catch the refusal in each reader.* `entry_keys` would still have no key, and
  EK1 would stay.
- *Rejected: expand first in `entry_keys`.* It would run macros in a save.

**Grade:** *measured*, by AG12 and AG13. A new reader that builds an unexpanded form is the
falsifier.
