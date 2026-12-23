# cranelisp-frontend — local conventions

The voice of the code: API gotchas, invariants, and known asymmetries for the
reader, AST builder, module-decl extraction, quasiquote/quote desugaring,
defmacro shape-recognition, and preamble capture. Owned by `/dev` when
narrow-deployed here. Direction/target shape lives in `design/frontend/`; the
public surface is `lib.rs` rustdoc + `public-api.txt` — neither duplicated here.

The frontend is **purely syntactic** (post-S76 W-Macro): text → `Sexp` →
`TypeExpr`/`Expr`/`ParsedEntry`. It names no `Type`, no backend crate, and does
**no macro recognition or execution** — only quasiquote desugaring (`lib.rs` BC
invariants 1–2).

## Submodule seam map (+ where each `#[cfg(test)]` lives)

| Submodule | Concern | Tests live in |
|---|---|---|
| `reader.rs` | source text → `Vec<Sexp>` (hand-written recursive-descent) | `reader/tests.rs` |
| `ast_builder.rs` | `Sexp` → `Expr` / `ParsedEntry` / `TypeExpr`; per-form + form-sequence | `ast_builder/tests.rs`; reference scope: `ast_builder/scope_tests.rs`; a definition's name: `ast_builder/definition_name_tests.rs` |
| `module_extract.rs` | peel `mod`/`import`/`export`/`platform` decls | `module_extract/tests.rs` |
| `quasiquote.rs` | `` ` ``/`~`/`~@`/`quote` → `macros/`-qualified ctor Sexps | `quasiquote/tests.rs` |
| `defmacro.rs` | defmacro shape-parse + per-clause defn synthesis | `defmacro/tests.rs` |
| `synth.rs` | synthetic-`Sexp` primitives (`sym`/`int`/`str`/`list`/`bracket`/`cons`/`nil`) shared by quasiquote + defmacro (audit R4/FIXME 0679) | **inline** `mod tests` |
| `preamble.rs` | leading `;;` block capture (spec §8.16) | **inline** `mod tests` |
| `nesting.rs` | the nesting limit's unit of count, its one diagnostic and the AST build's thread-scoped gate (spec §C.7) | gate: `ast_builder/nesting_tests.rs`; reader and lowering bounds: their own `tests.rs` |

**Asymmetry**: `preamble.rs` and `synth.rs` keep their tests inline; the larger
submodules use a sibling `{module}/tests.rs` file. Match the sibling convention
for new substantial submodules.

**`synth` is the ONE synthetic-Sexp kit** (FIXME 0679): quasiquote's
`macros/`-qualified ctor composites and defmacro's per-clause `defn`/`match`
scaffolding both build on `synth::{sym,reference,int,str,list,bracket,cons,nil,…}` — never
hand-roll `Sexp::{Symbol,List,Bracket}` + `next_synthetic_span()` inline. Spans
are opaque-unique (BC invariant 4), so consolidating never changed behaviour.

**`classify_head` is the ONE top-level-head classifier** (FIXME 0678/0703):
`build_form_inner` (dispatch), `is_top_level_form_sexp`/`head_is_top_level_form`
(build_form-vs-bare-expr routing), the public shape recognisers
`defmacro::is_defmacro`/`is_begin`, and `module_extract`'s peel dispatch (via the
`HeadKind::StructuralDecl(StructuralKind)` payload) all consume it — adding a
top-level head is exactly ONE edit in `classify_head`, and neither the test router
nor the int-consumed recognisers can drift. Do NOT re-derive an arm
(`head == "defmacro" || head == "defmacro-"`) anywhere: `is_defmacro` is public
and int-consumed, so drift there mis-routes real dispatch. Cross-crate straggler
for whenever int is next deployed: `src/expander.rs` hand-rolls an inline
`is_defmacro_form` instead of calling the exported `cranelisp_frontend::is_defmacro`.

## Reader token disambiguation (spec §1.7) — `read_form` dispatch order is load-bearing

`read_form` (`reader.rs`) dispatches by first byte in a fixed precedence: float
before int (capture the decimal point), int/number before operator (so `-3`, `+3`
are numbers), boolean before symbol (`true`/`false` only at a symbol boundary).
Reorder these and literals mis-tokenize.

- **Interior operator absorption** (`is_interior_operator_char` = `+ * = < >`,
  and NOT `/` or `.`): a run of these chars is absorbed into a symbol token ONLY
  when immediately followed by another symbol char (`char->digit`, `lt<=fb`) —
  see `consume_symbol_chars` + the `interior_operator_run_then_symbol` lookahead.
  A *trailing* run is left for the operator reader (`->` standalone, `a <= b`).
  `/` and `.` are excluded because they are structurally significant (module
  qualifier / dotted member) and must not be silently swallowed.
- **`-`/`+` are number-or-operator** (`read_minus_or_number` / `read_plus_or_operator`):
  followed by a digit → number, else the run finishes through the ONE operator
  tail `read_operator`, which every operator run shares. An operator run
  immediately followed by a digit is a hard error there (spec §1.4.2), however
  the run began (`+*1`, `->1`, `**1` all reject).
- **`:`-prefix** (`read_colon_prefix`): the reader reads the annotation
  (`:Name`, `:mod/Name`, `: (Fn …)`) AND its subject, and returns ONE
  `Sexp::Annotated` node. A `:` with no type or no following form is a located
  reader error (`annotation missing type expression` / `annotation missing
  expression`).
- Reader macros desugar at read time: `'x`→`(quote x)`, `` `x ``→`(quasiquote x)`,
  `~x`→`(unquote x)`, `~@x`→`(unquote-splicing x)`, `#(...)`→`(anon-fn (...))`.
  `%n`/`$name`/`&name`/`name#` produce plain symbols the AST builder later gates.

## `:Type` binds the FOLLOWING form, everywhere (BC invariant 9; spec §1.4.5/§2.3.8)

Annotation folding is single-sourced in the reader: an annotated operand is
ONE `Sexp::Annotated` node, and `build_expr` lowers it to `Expr::Annotate`.
Every operand position therefore holds exactly one child. Address operands by
index, build each with `build_expr`, and check arity by index or length
(`if`, `fn`, `match`, `defn` and its variants do). Do not reintroduce a
consumed-width helper; it can only ever return one.

- **Single-body operand positions** (a body that must be the LAST form) route
  through **`build_body_to_end`** (`design/frontend/enforcement-matrices.md` §1)
  — the let body, impl-method body and `trace` operand. It rejects any form left
  after the body at that form's span, so `(form … body junk)` is a located
  error, not a silent drop. A raw `build_expr` for such a body without the tail
  check is the defect the seam closes. `parse_defn`/`build_defn_variant` check
  their own tail by length. A trait method's tail is NOT a caller:
  `build_method_sig` preserves one raw trailing element for typecheck.

- **The reader** rejects a dangling qualifier where the token is formed (the only
  site adjacency is known): `:foo/`/`:a.b/` (empty local half) and `/bar` (empty
  module half) are located reader errors; a bare `/` division stays legal
  (`reader.rs` `read_qualified_tail`→`consume_dotted_module_path`, `read_operator`
  `/`-guard; S114 RA, spec §1.4.5/§8.5.1). The two dotted-module loops are ONE
  `consume_dotted_module_path` helper (audit R7); bare dotted SYMBOLS
  (`Option.Some`) read via `read_dotted_name`.

- **Stacked annotation runs** (`:Eq :Display a`) on a parameter can only be
  trait bounds, so `annotation_run_carrier` folds a run of length >1 into
  `TypeExpr::Bounds` of `BoundRef`s; a run of length 1 is left as the built
  `TypeExpr` for typecheck's try-type-then-trait disambiguation (spec §3.9.3).
- **`bound_from_annotation` is the ONE annotation-to-bound conversion**
  (`design/frontend/ast-builder.md` §4.1): a parameter's run, a bound type
  variable's run (`build_bounded_var`) and an impl target's constraint all use
  it. It reads the annotation `Sexp`, keeps an applied bound's arguments as
  written, and refuses a shape that cannot name a trait. Do not reintroduce a
  reshape from a built `TypeExpr`; that is how an applied bound lost its
  argument.
- **An annotated form in a type position is a bound type variable**
  (`TypeExpr::BoundedVar`); its subject must build to a `TypeVar`. Which
  positions admit one is typecheck's.

## Qualified-name splitting (§8.5) — split at the LAST `/`, guard both halves

`split_qualified_name` (`ast_builder.rs`) is the **ONE** frontend qualified-name
splitter (audit R2/FIXME 0677): a written `module/Name` splits at the LAST `/`
onto `Some((module, bare))` only when both halves are non-empty, else `None`.
`type_ref_from_name`, `trait_ref_from_name` and `reject_qualified_binder_head`
all delegate to it — no per-site
`rsplit_once` copies (the split grammar cannot drift). Stuffing a whole slash-name
into the bare-name slot re-roots it under the current module (the **D-qual**
defect class, S91). Every impl trait-name / target / constraint / applied-head
position routes through the splitter (`build_impl_target`).

`reject_qualified_binder_head` is the **dual** of these splitters: a reference
splits `module/Name` and reaches across modules; a declaration binder MUST be
bare, so a qualified spelling rejects (spec §5 binder-positions table, S113). It
uses the SAME both-halves-non-empty predicate — a bare `/` (division operator)
splits to empty halves and is NOT qualified (Principle 16).

**The `.` (dotted) axis is the SAME one predicate** (S115, spec §5 `[S115]`,
0702 Ruling 1): a dotted spelling in ANY binder position is a located
compile-time error too, because `.` is type/trait *qualification* — a reference
device — and the language has no notion of binding into a nested path. The
widening is exactly **one** sibling splitter `split_dotted_name` (rsplit at the
last `.`, both halves non-empty, mirroring the `/` guard). For binder checks it
is consumed **only** inside `reject_qualified_binder_head`; its one reference
reader is `module_extract`'s entry classification, which derives a dotted
entry's bound `local` (`Type.member` binds `member`) and recognises a non-bare
member-glob parent (`design/frontend/modules.md` §2.2). Two structural rules
hold the single source (Principle 7; 0703's no-new-mirror constraint):

- **`split_qualified_name` stays `/`-only — never widen it.** It serves
  REFERENCES, where a dot is legal (`Maybe.Some`, `core.io/pure`, dotted module
  paths in imports); splitting those would corrupt them.
- **No second `.`-checker for binder purposes.** Do not add a `contains('.')` at
  a call site or a per-position dotted gate — route the site onto the helper
  instead. The `mod`/`platform` `/`+`.` guard (`module_extract.rs`) is a
  *module-phase* rule (spec §5.8/§5.10), a different phase, not a mirror.

**A definition's name goes through `reject_invalid_definition_name`**
([binder heads §7](../../design/frontend/binder-head-reject.md#7-a-definitions-name-is-one-that-source-can-spell);
spec §1.4.9). It calls `reject_qualified_binder_head`, then asks the reader
whether it reads the whole text as one symbol, less the marked `$x`, `x#`, `%1`
and `&x`. A new definition head calls it; a new local binder calls the qualified
reject alone. Keep no second scanner over the character classes. `mod` and
`platform` names ask the same test and refuse an operator too. A key of the
compiler's own (`(macro m 0)`) therefore cannot stand in a form:
`synthesize_macro_clause_defn` writes the placeholder `macro-clause` and sets the
caller's key on the built `Defn`.

**A clause's own locals are spelled in `ClauseLocals::name` alone**, as
`clause<n>-…` with the smallest `n` no symbol of the clause's parameters or body
(quoted data included) starts with, so no name the clause holds, written or built
by a macro, can meet one, and the locals depend on the clause's text alone
([clause synthesis §2.4](../../design/frontend/defmacro-synthesis.md#24-the-clauses-own-local-names)).
Do not write one as a literal in a chain builder.

The reject fires on the dotted spelling **independent of each site's case gate**
(`is_uppercase_start` keys on the after-separator segment, so `A.b` would
otherwise pass a matchable-ctor gate); the helper is called BEFORE the case check
at every site that has one. The shared message is **position-neutral** — "a
binder must be a bare (unqualified) name", never "definition head" — because the
ONE string is emitted at head AND `let`/`match`/param positions (FIXME 0711); do
not thread a position noun through the call sites.

**Landed binder-reject sites** (all see raw pre-int source, so the reject is
sound; each enforces BOTH the `/` and `.` axes through the one helper): the
**`deftype` type parameter** (`build_type_head`'s param map — the last site to be
routed, S115; it was the one binder position that never called the helper, so a
qualified param died downstream as an incidental `module … not found` at a
degenerate `0..0` span) and the §5 native heads (defn / deftype-both-arms / deftrait-caller /
defmacro / method-sig / con_var); `deftype` **constructor names** (both arms) and
**field names** (both arms); `defmacro` **params** (`parse_param_sequence`, the
one rule for the top-level list and bracket patterns); the `import`/`export` **module alias** and a **renamed entry's local**
(`module_extract`); and — **since S114 W-D2** — the **value-level local binders**:
`defn`/`fn`/`defmacro` params (`build_annotated_params`, both arms), `let` names
(`build_let_bindings`), and `match` var-patterns (`build_pattern`, the lowercase
var arm AND each ctor-pattern binding symbol — NOT `children[0]`, the ctor name,
which is a reference). `mod`/`mod-` and `platform` names enforce their own
simple-symbol rule (reject `/` AND `.`) at `module_extract.rs` (spec §5.8/§5.10 —
module-phase decls).

The value-level re-landing was gated on **0670**: int's expansion pass now SKIPS
binder slots, so a colliding local binder (`name`) is no longer mis-qualified to
`primitives/name` during macro expansion — a bare binder reaches these seams
unmangled and the reject fires ONLY on the user's WRITTEN qualified spelling (the
bare-colliding twin `(defn f [name] (str … name))` stays legal). The three
`build_form` seams that were the deferred exception (0670) now carry the reject;
do NOT re-add the old NOTE deferral.

**Invariant: a `TypeVar` never carries a qualified (`module/name`) spelling**
(Principle 18, FIXME 0589), enforced at EVERY point where type-var-ness is
decided — a qualified-lowercase name (`mod/x`) is NOT a bare type var (spec §3.3)
and routes to `Named(type_ref_from_name(…))`, or (in a binder slot) rejects. The
decision points share the predicate `names_a_type`: `build_type_expr` (every
type position, a bound type variable's subject included → Named), and
`build_impl_target` (impl-target type args → Named; the `:Constraint var` arm
rejects a qualified constrained var as a binder, like con_var §3.1). The S109
typecheck mint guard (`!contains('/')`) stays as the downstream backstop; these
frontend legs make the routing correct where the decision is made. When you add a
new type-var/type-arg decision point, it enforces this same invariant — do not
re-list a count here, honor the invariant.

## Known open defects (RED guards — the test is the record, no FIXME file)

None currently open. (The S107 **deftype-ctor trailing-form** silent-drop —
`(deftype Box (Box [:Int n] extra))` dropping `extra` — was FIXED S114 W-D1:
`build_constructor_def`'s `Bracket` arm now requires the field bracket to be the
LAST form, else rejects the trailing form located. Guard now GREEN:
`tests/spec_05_definitions.rs::deftype_ctor_trailing_form_after_field_bracket_rejected_neg`.)

## Intentional NYI gates in `build_expr` — not bugs

`reject_non_ring0_symbol` + `build_list_expr` reject `%param`, `$gensym`,
`&rest`, trailing-`#`, `anon-fn` (`#(...)`), and `par-let` with "not yet
supported" messages that name the explicit spelling to write instead. These are deliberate gates on reader-accepted
syntax, not defects. `quote`/`quasiquote`/`unquote` reaching `build_list_expr`
is an error ("should have been expanded") — they must be desugared upstream.

## `reject_reserved_binder_name` — spec §2.9's words, binder positions only

`RESERVED_BINDER_NAMES` (`ast_builder.rs`) is spec §2.9's `reserved_word` list,
in its order; a unit row compares the two, so a spec change is one edit here.
Every binder and definition position calls the reject before the qualified-name
reject: definition, method and product-field names, parameters, `let`, `fn` and pattern
binders, type-variable binders, macro names and parameters, and a renamed
import's local, and in `module_extract` a module or platform declaration's name
and a module alias. A sum payload label mints no name and is not a binder (spec
§5.2.2), so it may be a reserved word (`FieldKind` in `build_field_list`). Head and reference position is not a binder, so `(trace expr)` and
`(match …)` dispatch as forms. `begin` and `lambda` are outside §2.9 and stay
bindable.

## Nesting limit — one count, three walks (spec §C.7, row NL-1)

Design: `design/frontend/frontend.md` §4. What an editor must not break:

- **One unit.** Every walk counts through `nesting::Descent` (or the reader's
  `Reader::nested`): a list, vector or annotated form is one level, an atom
  none. Do not add a second counter or a per-arm check.
- **The gate sits at the four builder primitives** — `build_form_inner`,
  `build_expr`, `build_pattern`, `build_type_expr` — as a `GateLevel` guard.
  A new builder arm that recurses through them is counted with no edit; one
  that recurses some other way must route through a primitive.
- **The quote lowering checks emitted depth before it builds a cons chain.**
  Building first and refusing after lets a long list's chain exhaust the
  stack on drop.
- **Fixed-shape brackets** (`let` bindings, parameter vectors, arm vectors)
  take no gate level but do take a fold and reader level, so a form near the
  limit through `build_form` is refused by the fold first; the gate tests
  drive those forms through `build_form_inner`.
- Debug frames are large (the fold about 10 KiB a level): run module tests at
  the limit through `nesting::on_compile_stack`, the binary's 64 MiB stack.

## Reference scope (row MH-1) — copied at references, read nowhere

Design: `design/frontend/reference-scope.md`. A symbol's `ReferenceScope` is
copied onto `Expr::Var`, a constructor pattern's `SymbolRef`, `TypeRef` and
`TraitRef` (including a bound's), and ignored everywhere else; no syntactic
decision reads it.

- **`Enclosing` is named in three non-test places only:** the reader's
  `source_symbol`, `synth::sym`, and the applied type-variable head in
  `build_type_expr_from_list` (a type variable is never scoped). Any other
  `ReferenceScope::Enclosing` in non-test source is a reference dropping its
  symbol's scope.
- **A definition the compiler refers to is written by `synth::reference`,** the
  one place that names `Module`: `macros/SexpList` or `primitives/String` is then
  read at that module, and a program's alias of the same name does not redirect
  it. Never give `synth::sym` a qualified name.
- A reference site reads name, span and scope together
  (`expect_reference_symbol`, or a three-field match); binder and syntax sites
  match the scope with `_`.

## Synthetic spans: one global atomic (BC invariant 4)

`quasiquote::SYNTHETIC_SPAN_COUNTER` (`AtomicU32`, starts at `1_000_000` above any
realistic source offset) is the ONE source of synthetic spans; `defmacro::next_span`
delegates to `quasiquote::next_synthetic_span`. Never mint a second counter —
uniqueness across a session is the invariant.

An auto-gensym name (`x#`) draws on no counter
([quasiquote fold §9](../../design/frontend/quasiquote-fold.md#9-auto-gensym-names)):

- `Templates::generated_name` is its one maker. It emits an expression that joins
  `x__auto_<n>_` to the clause's `call` parameter, so the macro receives the final
  name and nothing reads an output for one.
- It is refused anywhere but directly in a macro clause, outside a function.
  `expand_clause` is a clause's entry and `expand_quasiquotes` every other form's;
  `desugar_form` chooses for a form given to the builder.
- `is_function_head` is the one list of function heads, shared by the builder and
  the fold. A new function head goes there.

Two kinds of synthesised node carry a SOURCE span, each taking the span of
the one written node it replaces, so uniqueness holds:

- `defmacro`'s `:macros/Sexp` body annotation (`constrain_to_sexp`) takes the
  clause body's span, so a non-`Sexp` body is reported there (spec §9.9.1).
- Each quote-lowering container (`macros/SexpList`, `SexpBracket`,
  `SexpAnnotated`) takes its written form's span, and a lowered root the
  quote form's (`design/frontend/quasiquote-fold.md` §8.2). Cons cells,
  `sconcat` joins and lowered atoms stay synthetic.

## Caller contracts (enforced with diagnostics, not silent)

- `build_form` rejects `begin` (flatten via `flatten_begin` first),
  `mod`/`import`/`export`/`platform` (peel via `extract_module_declarations`
  first), and returns `Vec<ParsedEntry>` because `deftype` yields a `TypeDef` plus
  one `Constructor` per variant (source order). Macros must be expanded first —
  an unexpanded macro call becomes a silent `Expr::Apply` and fails later.
- `build_forms` is the top-level `:Type`-pairing seam; it DROPS `ParsedEntry::Macro`
  and `::Constructor` (handled by the macro pipeline / ADT synthesis, not the
  `TopLevel` dispatch). A trailing `:Type` with nothing to bind is a parse error.
- `extract_module_declarations` requires `containing_module`: each specifier is
  read through `cranelisp_types::ModuleReference::read`, the one reader of a
  written module path (`design/frontend/modules.md` §3). A spec's `module` is
  `Parent` for `super` and `Path` otherwise, so no spec holds the spelling
  `super` (BC invariant 3); a `None` answer, `super` in a top-level module, is a
  located error for either form. Keep no `"super"` comparison here.
- `import` and `export` share **one pair parser** (`parse_pair_form`); they differ
  only in the record they wrap and the form noun in diagnostics. Do not add an
  export-side copy — that is how exports lost `(path alias)` (ACT-1056). Each
  names-list element is classified on its own into an `ImportEntry`, and `local`
  is derived there once; consumers never re-derive it.

## deftype field desugaring

The parsed head preserves whether its parameter list was omitted or written,
and a parsed field temporarily preserves a missing type only so the builder can
report the field's own span. A bare head is monomorphic; a parenthesized head is
the complete parameter list. Every field must have a written type, and every
type variable in that type must be declared by the head. Validation completes
before any `ParsedEntry` is emitted.

## Debugging

Everything here is a pure function (`&str`/`&Sexp` in, value out) — unit-testable
with no session (Principle 5). No frontend-specific env/trace flags exist; codegen
traces are the backend's. Render an offending `Sexp` in a diagnostic via
`Sexp::format_flat()`, never `{:?}` (the 0500 rendered-diagnostic class — `{:?}`
leaks `Span { .. }` dumps into user text). REPL `/expand` exercises quasiquote.
