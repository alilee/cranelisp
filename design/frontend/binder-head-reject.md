# Binder-Head Rejection

Interior design for the frontend's binder rule. Spec anchor:
`spec/05-definitions.md` §5 intro — **"Declaration heads are binders"**.

A binder introduces a **new** name into the current module or scope. It must be a
**bare** symbol: a qualified (`fmt/foo`) or dotted (`a.b`) spelling in any binder
position is a located compile-time error. This is the exact dual of the §8.5
reference rules — a reference splits `module/Name` and reaches across modules; a
binder stays bare, because the language has no mechanism for declaring a name
into another module, and no notion of a nested path a dotted binder would name.

## 1. Why reject rather than re-root

Re-rooting a qualified binder under the current module is the plausible
alternative, and each of its outcomes is worse than an error:

- `(defn fmt/foo [x] x)` would bind `user/fmt/foo`: the REPL echoes success <!-- doc-check: literal reason="Illustrative language symbols" -->
  while `--run` fails later at the reference site with an incidental "module
  `fmt` not found" — a **mode-divergent** face.
- `(deftrait fmt/Foo …)` would bind when a module `fmt` exists and fail at a
  degenerate `0..0` span when it does not.
- `(deftype A.B [:Int v])` would declare type `user/A.B` and mint constructor <!-- doc-check: literal reason="Illustrative language symbols" -->
  `user/B`, because the dotted head is re-read downstream as a `Type.Ctor` <!-- doc-check: literal reason="Illustrative language symbols" -->
  member spelling — **constructor identity corruption**, the outcome the rule
  most needs to make unreachable.

The reject turns each into one located parse-time diagnostic that names the fix.

## 2. The seam — one shared reject

`reject_qualified_binder_head(name, span)` sits beside `reject_reserved_binder_name`
and is applied at every binder position. The two are siblings: one gates reserved
names, one gates qualified and dotted spellings, and both are single-sourced so
every site enforces the identical rule (Principle 7; Principle 18 — enforce where
binder-ness is decided). A third sibling refuses `self` at the type-variable
binders only — a `deftype` parameter, a con_var and an impl-fixed variable —
because `self` stays a legal value binder
([trait and impl heads](trait-impl-head-parse.md) §3.1). There are **no per-form copies**. Bringing a new binder
position under the rule is a routing onto the helper; adding a predicate at the
site would be a mirror.

**Predicate.** A name is qualified iff splitting at the last `/` yields two
non-empty halves; dotted iff splitting at the last `.` does — the same guard the
reference splitters use.

> **The both-halves-non-empty condition is load-bearing** (Principle 16). A
> coarse `name.contains('/')` rejects the division operator: `Num` declares a
> method **named `/`** (`(deftrait Num … (/ [a b] self))`), so the whole prelude
> would fail to compile. `/`, `foo/` and `/bar` all split to an empty half and
> are therefore **not** qualified — exactly as the reader keeps a bare `/` a bare
> operator name. The same reasoning covers a lone, leading or trailing `.`.

### 2.1 Diagnostic shape

One `parse_err` at the span of the offending name, rendering the form via
`Sexp::format_flat` and never `{:?}`, naming the bare name the user most likely
meant to bind.

The message is **position-neutral**: *"a binder must be a bare (unqualified)
name"*, with no "definition head" noun, so the one shared string reads correctly
at a `let`, `match` or parameter position as well as at a declaration head. Do
not thread a position noun through the call sites.

### 2.2 The `.` (dotted) axis

`.` is reserved for type and trait qualification. **Reference** positions stay
legal — the dotted constructor-pattern head `(Maybe.Some x)`, dotted var, call
and type references — and the line is drawn at binder versus reference, identical
to the `/` rule. Three structural constraints hold it:

1. **`split_qualified_name` stays `/`-only. Do not widen it.** It is the
   *reference* splitter that `type_ref_from_name` and `trait_ref_from_name`
   delegate to; widening it to `.` would corrupt legitimate dotted references
   such as `Maybe.Some` and `core.io/pure`.
2. **One sibling dotted splitter, `split_dotted_name`,** with the same
   both-halves-non-empty discipline. Its one binder consumer is the reject
   helper; its one other consumer is module extraction, which derives a dotted
   import or export entry's bound member from it (`modules.md` §2.2) — a
   reference decomposition, not a binder check. There is no second `.`-checking
   predicate anywhere — no scattered `name.contains('.')`, no per-position
   dotted gate.
3. **The helper fires on either split**, checking `/` first so a `module/…`
   binder reports the qualifier fault.

Every binder position inherits the `.` reject, because the reader delivers `a.b`
as a single `Sexp::Symbol` and every position threads that symbol through the one
helper. A site's case check is no substitute: `is_uppercase_start` inspects only
the segment after the separator, so it cannot tell a dotted spelling from a bare
one. `build_type_head` rejects at the head
span before constructor synthesis runs, so the corrupted constructor of §1 never
forms.

## 3. Binder-position coverage against spec §5

| Spec §5 binder case | Covered by |
|---|---|
| `defn`/`defn-` head, and impl-body method-defn head | `get_defn_name` — one shared caller |
| `deftype`/`deftype-` head | `build_type_head`, both arms |
| `deftrait`/`deftrait-` head | `build_trait_head`, both arms |
| `defmacro`/`defmacro-` head | `parse_defmacro` name |
| deftrait method-signature name (§5.3.3) | `build_method_sig` |
| `def`/`const` head (macro route) | post-expansion, with the §4 int re-anchoring for the span |
| con_var (§5.3.2) | `parse_trait_head_shape` con_var arm |
| impl-fixed binder, `(X [a])` (§7.1) | `parse_trait_head_shape` bracket arm, `impl_fixed_variable` ([trait and impl heads](trait-impl-head-parse.md) §3) |
| deftype variant-constructor name (§5.2.2) | `build_constructor_def`, both arms |
| deftype field names (§5.2.6) | `build_field_list`, both arms |
| deftype type parameters (§5.2) | `build_type_head` parameter map |
| value-level locals (params, `let`, `match`) | `build_annotated_params` (covering `defn`, `fn` and `defmacro` parameters), `build_let_bindings`, `build_pattern` var and constructor-binding arms |
| `import`/`export` module alias and export mount (§8.3.4, §8.4.4) | the shared module-specifier parser ([modules.md](modules.md) §2.1) |
| renamed import or export local name (§8.3.4, §8.3.5) | the shared names-list parser ([modules.md](modules.md) §2.1) |
| `mod`/`mod-` name (§5.8) | **not this seam** — a module-phase declaration. `module_extract` enforces its own simple-symbol rule, rejecting `/` and `.` because either would corrupt the composed module path |
| `platform` name (§5.10) | **not this seam** — same module-phase rule as `mod` |

Every row is covered on **both** the `/` and `.` axes by the same helper. In a
constructor pattern, `children[0]` is a **reference** and is not a reject site;
the binding symbols are.

The value-level rows rely on int's expansion pass skipping binder slots
(`design/int/expansion-qualification-scope.md`): a bare local binder that
collides with an imported name reaches the builder unqualified, so the reject
fires only on a qualified spelling the user wrote.

Two placement judgments are load-bearing:

- **The trait-name reject lives in `build_trait_head`, not in the shared shape
  parser.** `parse_trait_head_shape` serves both `deftrait` and `impl` slot 1,
  and `impl` slot 1 is a trait *reference*, where a qualified spelling is legal.
  The shared parser stays shape-only; the binder policy is the deftrait caller's
  (`trait-impl-head-parse.md` §3).
- **The con_var reject does live in the shared shape parser,** because a con_var
  is a binder in both `deftrait` and the echoed `impl` head. The bracketed
  binder's reject sits beside it, because the shared parser is the one place that
  reads the bracket; `impl` then refuses the bracketed shape outright.

## 4. Span provenance across macro expansion

For a macro-route binder — `def`, `const`, or any user macro whose expansion
emits a qualified head — the rejection fires on the **expanded** form, but the
diagnostic must point at the **user's written form**.

**The frontend seam cannot satisfy that alone.** Int's macro pipeline gives macro
output fresh unique synthetic spans. The reject still fires, but its location is
a synthetic offset, and for `def` (which mangles an inner name) the
first-processed head is the synthesised one.

Two alternatives are rejected:

- **Preserving source spans through the marshal boundary** collides with the
  span-**uniqueness** invariant. The span-keyed carriers require every node in an
  expanded body to have a unique span; a node cannot carry both a source-anchored
  span for diagnostics and a unique synthetic span for carriers in one field.
- **A pre-expansion special case for `def`/`const`** would be a second
  binder-reject seam that knows specific stdlib macro names, privileging a module
  by name (Principle 19) and re-opening the per-form drift the shared helper
  closes.

The adopted shape is a **paired int-side re-anchoring**: when int drives the
builders over macro-expansion output and gets back a `ParseError` at a synthetic
location, it relocates that error to the origin form's span, which it already
holds. Span uniqueness stays intact and the diagnostic gets a real location.
`design/int/macro-diagnostic-reanchoring.md` owns that half. A directly written
head is never marshalled and carries its real reader span.

## 5. The annotation path is a sibling seam

A qualified-lowercase annotation (`:user/int`) is the same *family* — a
qualified-name lexical-class decision — but a different seam, and conflating the
two produces the wrong fix. An annotation is a **reference** position, where a
qualifier is meaningful, so the answer is correct routing, not rejection.

`build_type_expr` is the one place type-variable-ness is decided. Its uppercase
test inspects only the segment after the last `/`, so without routing a
lowercase qualified name would become a `TypeVar` carrying a `/` — and a type
variable is a bare lowercase identifier that must never carry one. A symbol
containing `/` therefore routes to `Named` through the reference splitter, which
makes the eventual unknown-type error name the module. Typecheck's own guard
against a slash-carrying type variable is a downstream fence, not the decision
point.

## 6. Testability

Every site is a pure `&Sexp`/`&str` function, unit-testable with no session.
Three classes of assertion, each discriminating something a weaker test would
miss:

- per site, a qualified head → located error with the span on the head and the
  bare fix named, **plus** a bare-head positive twin that still parses;
- the shared-seam property — a qualified head rejects identically whether reached
  through `parse_defn` or `build_impl_method`, which proves no impl-method copy
  grew;
- the division fence — `(deftrait Num … (/ [a b] self))` still parses, and
  `(/ 6 2)` still evaluates. This is the acid test that the predicate has not
  over-reached.

The macro-route span provenance (§4) is an e2e question, and it is the durable
proof of the int seam's obligation.

## 7. A definition's name is one that source can spell

**In source** (S130). Required by language
[§1.4.9](../../spec/01-lexical.md#149-names-introduced-by-definitions)
([Q-0084](../../sprints/questions/ruled/Q-0084-names-only-a-macro-can-make.md),
answer A).

A macro builds a symbol from any text, so `(SexpSym "q$r")` reaches a definition
head that no source could have written. Without a check, the compiler took a name
holding `$` for one of its own and left the definition out of the saved file. One check at the
definition heads refuses such a name, whoever wrote the form.

### 7.1 One test, and it is the reader

A definition's name is a simple symbol (spec §1.4.1) or an operator symbol
(§1.4.2). The test has two parts, and neither restates a character class:

1. **The reader reads the whole text as that one symbol.** `read_whole_symbol`
   in `reader.rs` runs the reader's own form entry on the text. It answers only
   for a symbol whose text equals the input, with nothing left over, and says
   whether the symbol is an operator or a word. A space, a quote, `$` inside a name, a number, `true`, a non-ASCII
   letter, the empty text, and a trailing operator run (`a->`) all fail.
2. **It is not one of the reader's marked symbols:** `$x`, `x#`, `%1`, `&x`. The
   reader reads each as one symbol, but none is a name. The builder already
   recognises all four in `reject_non_ring0_symbol`; `spelled_definition_name`
   asks that function, discards its text, and then asks part 1.

The qualified and dotted reject (§2) runs first and keeps its message, so `a/b`
and `a.b` never reach this test.

The reader accepts `!` in an operator, and `!=` is a standard-library method,
but §1.4.2's grammar leaves `!` out. The test follows the reader; the grammar is
`spec`'s to correct.

**Rejected:** a second scanner over the character classes. It would share the
classes and still drift on the rules between them: the interior operator run,
the digit after an operator, `true` and `false`.

### 7.2 Which heads take it

The check is a **separate function**, `reject_invalid_definition_name`. It calls
`reject_qualified_binder_head` and then §7.1, and every definition head calls it
in place of that reject.

| Definition | Site | Takes the check |
|---|---|---|
| function; `impl` method | `get_defn_name` | yes |
| type, bare and with parameters | `build_type_head`, two arms | yes |
| constructor, bare and with fields | `build_constructor_def`, two arms | yes |
| product field; sum payload label | `build_field_list` | yes, both: a label is not a binder, but a saved one must read back |
| trait | `build_trait_head` | yes |
| trait method, operators included | `build_method_sig` | yes |
| macro | `parse_defmacro`, the name | yes |
| `mod`, `platform` | `parse_mod_decl`, `parse_platform` | yes, through `is_simple_module_name`: §7.1 beside their own `/` and `.` rule, with their own message. An operator is refused too, because this position takes a simple symbol (§5.8, §5.10). Source only: no macro can emit either (spec §8.12.1) |
| parameter, `let` and pattern name, type variable, import alias and rename | their sites in §3 | **no** |

The last row is why the check is not put inside `reject_qualified_binder_head`:
those sites share it, and the ruling is about a definition's name. A local name
is never a table key and never saved alone. It can meet an internal *local* name
in a macro's clause, which is repaired there
([clause synthesis §2.4](defmacro-synthesis.md#24-the-clauses-own-local-names)).
*Falsifier:* a local name source cannot spell that changes a result. One was found,
in a macro's parameter (XN4, §7.8).

An `impl` head's trait and type are references. They need no check: a name no
definition can have resolves to nothing.

### 7.3 Generated names and the compiler's own

| Name | Result | Why |
|---|---|---|
| `foo__auto_0_08481e60e6bc_0`, from `foo#` in a macro's template | accepted | Letters, digits and `_` after a stem the reader read. The macro's output holds the final name before any head is checked ([auto-gensym names](quasiquote-fold.md#9-auto-gensym-names)) |
| `foo#` itself at a head outside a template, and `$foo` | refused, as a written name | Marked symbols |
| `(expression)`, the prompt's wrapper (row XN-1) | never checked; refused if a program builds it | The binary makes that `Defn` directly (`wrap_exprs_as_defns`), so it passes no head. Read as source it is a list |
| `(macro m 0)`, a macro's clause (row XN-1) | never checked; refused if a program builds it | It is set on the built `Defn`, below |

**The clause's name is never in a form.** A clause is synthesised as a `defn-`
form and built through `get_defn_name`. With `(macro m 0)` at that head, the
check would refuse every `defmacro`; a check that accepted the spelling would let
a program's macro define it. So a compiler's own name enters as a `Defn`'s name
and never as a symbol in a form:

- the synthesiser writes one fixed, spellable name, `macro-clause`, at the head of the
  form it builds;
- it then sets the clause's key, `macro_clause_name(macro, index)`, which the binary
  passes as an argument, on the built `Defn`
  ([clause synthesis §2](defmacro-synthesis.md#2-clause-synthesis)). The fixed name
  never leaves the crate, so a clause without its key cannot be handed on.

A program's own function `macro-clause` is therefore an ordinary function, and a
macro named `/` has a head that builds.

### 7.4 The message

> `q$r` is not a valid name for a definition: a name starts with a letter or `_`
> and goes on with letters, digits, `_`, `-`, `?` or `!`, or it is an operator
> such as `+` or `->`

It is located at the name. For a macro's output that is a synthetic span, which
the binary moves to the macro call (§4). The name is shown with control
characters escaped. `mod` and `platform` keep their own sentence, with "a simple
symbol".

### 7.5 What defined such a name

By a search, when the rule was made, of every `SexpSym` and every unquoted definition head in `stdlib/`,
`examples/`, `exemplar/`, `repl/`, `user/`, `tests/` and `src/`:

- **Standard library, and the copy in `repl/demos/lib/prelude.cl`:** `def` and
  `def-` define `<name>-def`. For a name of letters that is spellable. **For an
  operator it is not:** `(def ** 5)` defines `**-def`, which reads as `**-` and
  `def`, so it is refused although `**` is a legal name. Nothing in the
  repository does this. It is a `dev`(stdlib) matter: either the limit stands,
  or `def` forms another name for an operator. `const` adds no name. `derive` builds
  only local names (`__da3`) and a call's head.
- **Examples and exemplar:** none.
- **Tests that defined such a name on purpose when the rule was made:**
  `tests/repl_persist.rs::s130_mn1_macro_made_dollar_name_restarts_agree` (`q$r`)
  and `s130_mn2_impl_record_collision_is_refused_or_preserved` (`T$a`, `T$c`), for
  `test`; and the `q$r` case of
  `src/session_v4/cached_start_tests.rs::a_start_with_the_cache_holds_only_what_its_file_gives`,
  for `dev`. MN2's set-up can no longer be reached. Each becomes a refusal.
- **Saved files:** a file whose macro call defines such a name is refused at the
  next start, at that call.

### 7.6 Rows and grade

DN1 to DN5 and DN9 are module tests, in `ast_builder/definition_name_tests.rs`,
`module_extract/tests.rs` and `defmacro/tests.rs`; each of their plants was seen
to fail them. DN6 is the binary's and DN7 is `test`'s. No schema or ABI step is
this section's: the stored clause name is row XN-1's.

| Row | Observes | Plant |
|---|---|---|
| DN1, frontend | Each definition head of §7.2 refuses `q$r` (`Q$r` where a capital is needed), built by hand as a `Sexp`, at the name's span with §7.4's text. The same form with `qr` builds | each site in turn calling the old reject |
| DN2, frontend | The test alone. Accepts `foo`, `_x`, `a->b`, `do!`, `+`, `->>`, `!=`, `/`, `foo__auto_1000012`. Refuses the empty text, `q$r`, `$q`, `x#`, `%1`, `&x`, `a b`, `a;`, `a->`, `-3`, `+a`, `3`, `true`, `é`, `(expression)`, `(macro m 0)` | part 1 replaced by "holds no `$`"; part 2 removed |
| DN3, frontend | A parameter, a `let` name and a pattern name `q$r` still build | the check moved into `reject_qualified_binder_head` |
| DN4, frontend | Written `(defn $q [] 1)`, `(defn x# [] 1)`, `(mod $q)` and `(mod +)` are refused; a macro's template `(defn x# [] 1)` lowers, and its output builds with the final name | part 2 removed |
| DN5, frontend | A synthesised clause's head passes the check, for macros named `m`, `->` and `/` | the clause's key written at the head |
| DN6, `src/` | A macro of two clauses answers by each, and its table holds `(macro m 0)` and `(macro m 1)` and no `macro-clause`. A program's own function `macro-clause` beside it answers | the two clauses' names exchanged |
| DN7, end to end | Q-0084's program: `(md …)` is refused at the call, naming `q$r`; nothing of it is kept and the saved file does not change; with `qr` it is 7, and 7 after a restart. A macro that builds `(expression)` or `(macro m 0)` is refused the same way, and the prompt and `m` still answer. The prompt, `--run` and `--link` agree | the check removed |
| DN9, frontend (§7.7) | `(deftype $q A)`, `(deftype Q $q)`, `(deftrait $q …)` and `(deftrait ($q f) …)`, written, and with `q$r` built by hand, are refused at the name with §7.4's text. `(deftype q A)`, `(deftype Q q)` and `(deftrait q …)` keep the case rule's text. An `impl` of trait `$q` keeps its own | each of the three sites in turn with the case rule first |

**Grade.** *The test agrees with the reader:* **structural,** since it is the
reader. *Every definition head takes it:* **measured,** by DN1. *No definition has
a name of the compiler's:* **structural** for names of XN-1's form, since the only
way in from a form is a checked head. *Falsifier:* a `Defn`, type or trait that
reaches typecheck from a program by a path other than `build_form` and
`parse_defmacro`.

The clashes of two keys through a `$` made by a macro
([traits design](../typecheck/traits.md), the method key) are closed by it. A `$` in
a file's name stays possible and is outside the ruling.

### 7.7 Two findings of `review` on the built check

`qa` graded both (S130 evidence delta, §13.102) as DN7 and DN8. They are its
findings, not this section's rows of those numbers.

**DN8: a refusal that did not show the name. Repaired, in source** (S130). At
three places the case rule ran before §7.1, so `$q` was refused without being
named, which language §1.4.9 requires. The spelling check now goes first at each,
as at the parenthesised type and constructor heads:

- `build_type_head` and `build_constructor_def`: a bare symbol takes
  `reject_invalid_definition_name` before the case rule, whose text is unchanged.
- `build_trait_head`: it checks the head symbol, bare or first in its list,
  before `parse_trait_head_shape`. The shared parser has no such
  check, because an `impl`'s trait is a reference.

A lowercase qualified head, `(deftype m/q A)`, so gets the qualified message, as
`(deftype (m/q a) …)` does. Row DN9 holds it.

**DN7: `(defn +/+ [] 7)` is refused as a qualified name. Not small; carried.**
The reader takes `+/+` as one operator (language §1.4.2), and
`split_qualified_name` then cuts it at the `/`. Every other reader of a name does
the same, so accepting the definition alone would give a function nobody can
call, in place of a refusal.

- *Who reads the name at the use.* The frontend leaves a value reference whole.
  `split_qualified` in `crates/cranelisp-types/src/resolve.rs` cuts it at the
  *first* `/`, and gives "module '+' referenced by '+/…' not found".
- *How far it goes.* About 35 places in the frontend, types, typecheck, backend,
  platform and binary cut or test a name at `/` by hand. They include typecheck's
  own tests for a qualified name, macro-head recognition, dependency records,
  `/info` and the linker's key.
- *The repair, when taken.* A text whose first character is an operator character
  has no qualifier. It belongs in one splitter in types, which the others call:
  public API, so `arch` first. A module-qualified `m/+/+` then cuts at the first
  `/`, where the frontend's splitter now cuts at the last.
- *The other way out* is the user's: §1.4.2 could keep `/` out of the inside of
  an operator.
- *The same fault, accepted today, by reading only:* `+//` passes the head check,
  whose last `/` leaves an empty half, and the first `/` then reads it as `/` in
  a module `+` at the use. A leg for `qa` beside DN7.

### 7.8 The same rule for local names

Local names stay as they are: parameters, `let` names, pattern variables and macro
parameters do not take §7.1. [Q-0095](../../sprints/questions/ruled/Q-0095-local-names-that-source-cannot-write.md)
asked whether they should, and was withdrawn on 2026-12-22 with no change wanted. No
program is known to go wrong: the one that did, XN4, is repaired where the clause
chooses its locals ([clause synthesis §2.4](defmacro-synthesis.md#a-name-built-to-meet-a-local-xn4)).
Row DN3 holds the rule.

## Cross-references

- `spec/05-definitions.md` §5 — the binder principle and the per-site notes.
- `spec/08-modules.md` §8.5 — the reference rules this is the dual of.
- `design/frontend/trait-impl-head-parse.md` §3 — the shared-shape-parser versus caller-name-policy split.
- `design/frontend/enforcement-matrices.md` §3 — the reader's dangling-qualifier rejects, a different family.
- `design/int/macro-diagnostic-reanchoring.md` — the paired int seam (§4).
- `design/int/expansion-qualification-scope.md` — int's expansion pass skipping binder slots.
