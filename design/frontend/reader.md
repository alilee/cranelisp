# Reader

Interior design for `crates/cranelisp-frontend/src/reader.rs` — source text to
`Vec<Sexp>`.

## Structure

A hand-written recursive-descent parser over a `Reader` cursor that tracks a byte
position. There is no external parser library: the S-expression grammar is
regular enough that direct implementation is simpler and faster than a
combinator or PEG dependency, and it gives full control over diagnostics and
span tracking.

Every `Sexp` node carries a `Span`. Downstream stages — AST builder, typecheck,
codegen — propagate spans for user-facing diagnostics, and a node without a real
span degrades every error that reaches it, so span assignment is not optional
anywhere in the reader. Spans are `u32` byte offsets narrowed from the reader's
`usize` cursor without a check; a source unit of 4 GiB or more would wrap its
spans. That limit is accepted rather than guarded.

Symbol tokens carry their written text. The reader does not know whether a token
names a variable, a type, a module path or an operator; the AST builder mints the
identifier newtypes when it classifies the position.

## Token precedence

`read_form` dispatches on the first byte of each form, and the order inside that
dispatch realises the spec §1.7 precedence. The load-bearing cases:

1. a number reads the fraction before settling on an integer, so the decimal
   point is captured;
2. `-` or `+` immediately followed by a digit is a number, so `-3` is an integer
   rather than `-` applied to `3`;
3. `true` and `false` are booleans only at a symbol boundary, so `trueness` is a
   symbol.

### One operator tail

An operator run is entered three ways: by a leading `-`, by a leading `+`, or by
another operator character. Case 2 above is decided first: a sign immediately
followed by a digit is a number. Otherwise every entry consumes the rest of the
run and finishes through **one operator tail**, which applies the §1.4.2 rule —
an operator run immediately followed by a digit is a located error — and the
empty-module-half guard (`enforcement-matrices.md` §3.2). The three entries
differ only in how the run began.

A per-entry tail is the defect shape: a signed entry that returned its own symbol
read `+*1` as an operator and then a separate `1` while `*1` rejected. The guard
keys on operator text exactly `"/"`, which a signed run never is, so for signed
runs the shared tail applies only the digit rule. `-3`, `+3`, `-`, `->` and `+=`
read as written; `->3` and `+*1` reject at the run.

Strings take the spec §1.3.4 escapes; an unknown escape or an unterminated string
is a located parse error. `(` … `)` reads as `Sexp::List` and `[` … `]` as
`Sexp::Bracket`. Commas are whitespace (Clojure convention) and `;` runs to end of
line.

The reader accepts the whole spec §1 lexical grammar, including syntax the AST
builder does not yet lower. `%` parameters, `$name`, `&name` in expression
position, trailing-`#` auto-gensyms and `#(…)` all read as ordinary tokens or
forms, and the builder rejects each at its span with a "not yet supported"
diagnostic naming the explicit spelling. Keeping the grammar complete at the
reader means a later lowering changes one builder arm, and unsupported syntax is
reported where it was written rather than as a lexical failure.

## Reader macros

Sigils desugar at read time into ordinary list forms, so nothing downstream has
to know the surface spelling:

| Written | Read as |
|---|---|
| `'x` | `(quote x)` |
| `` `x `` | `(quasiquote x)` |
| `~x` | `(unquote x)` |
| `~@x` | `(unquote-splicing x)` |
| `#(…)` | `(anon-fn (…))` |

A `#` not followed by `(` is a located reader error, so a display-only marker
such as `#io` or `#closure` is rejected rather than read as data.

The quote family is then desugared into constructor applications by the AST-entry
fold (`quasiquote-fold.md`), not by the reader.

`:` is the annotation introducer and is **not** a sigil producing a list form.
`read_colon_prefix` reads the annotation half and the following subject and
constructs one `Sexp::Annotated` node; the fold is recursive, so every position
that can hold a form can hold an annotated form. `annotation-and-declaration-shape.md`
§2 owns that judgment, including the located rejection when the introducer is
followed by `)`, `]` or EOF.

## Qualified and dotted names

`/` and `.` are structurally significant inside a symbol, and the reader is the
only place where adjacency and emptiness are both known. A qualified name
requires **both halves non-empty**; a dangling qualifier (`foo/`, `:foo/`,
`:a.b/`, `/bar`) is a located error at the reader rather than a silent
degradation, while a bare `/` remains the division operator. The single dotted
module-path lexer is `consume_dotted_module_path`, used by both the symbol and
the annotation paths so the two cannot diverge. `enforcement-matrices.md` §3
states the rule and its fences.

A dotted *name* (`Box.v`, `Option.Some`, `Num.+`) reads as one
`Sexp::Symbol("Box.v")` and is transported verbatim — the reader is
member-case-agnostic and never splits or rewrites it. Resolution of the dotted
form is typecheck's. This is distinct from a dotted *module path* (`core.io/pure`),
which the reader only continues collecting across dots when a `/` follows.

## Nesting bound

The reader bounds its own recursion with `COMPILATION_NESTING_LIMIT`, counting
levels as [the master design](frontend.md#4-the-compilation-nesting-limit)
defines them: a list, a vector and an annotated form each take a level, and an
atom takes none. A sigil reads as the list it becomes (`'x` is `(quote x)`), so
it takes a level, and `#(…)` takes two. The count therefore covers every way
`read_form` re-enters itself, not only brackets the user wrote, so a run of
thousands of stacked quotes or annotations is bounded like a run of parentheses.

The count is a field of the `Reader` cursor, raised when a compound form is
entered and restored when it closes. Both `parse` and `parse_preserving_comments`
build the same cursor, so both refuse at the same place, and `parse_type_expr`
inherits the bound through `parse`.

A form that would open at the level past the limit is refused before it is read,
as a located parse error on its opening byte: the `(`, `[`, sigil, `#` or `:`.
Its end has not been read, so the opening byte is the whole of what can be
located, and it is a written position by construction.

## Comment preservation

`parse` discards comments; `parse_preserving_comments` emits them as
`Sexp::Comment(text, span)` nodes. The flag lives on the `Reader` and defaults to
off, so the compiler pipeline pays nothing: no filtering pass, no allocation, and
no downstream stage that can encounter a comment node. `/source` and the REPL
pretty-printer are the consumers that need the preserving mode (repl/spec.md
§10.3).

**Stored text.** The `;` marker and exactly one following space are stripped; a
bare `;` stores `""`. Interior alignment after that one space is content and is
preserved. The trailing newline is never included. The span covers the `;`
through the last non-newline character. `format_flat` re-emits the canonical
`; text` form, so a comment round-trips.

**Position.** Comment nodes appear where they occurred: as siblings inside `List`
and `Bracket` children, among top-level forms, and at the end of the vector for
end-of-file comments. The reader does not distinguish standalone from inline
comments — both are `Sexp::Comment` positioned by source location. This means a
comment inside a form appears between the forms it separated, which is what makes
faithful re-rendering possible.

**Isolation.** The AST builder, typechecker and backend must never encounter a
`Sexp::Comment`. The primary mechanism is that the pipeline uses `parse`. The
builder additionally skips comment nodes where it iterates children, as
defence-in-depth against a future caller that feeds preserving output into the
pipeline; adding the variant already forces exhaustive-match updates, so the skip
arms cost nothing extra. Typecheck and backend never see `Sexp` at all, so the
isolation boundary is the Sexp-to-AST translation and nowhere else.

The leading comment block has a second, separate consumer: the module preamble
(`module-preamble.md`), which re-scans the raw source head rather than reading
the comment stream, because the blank-line boundary rule is not recoverable from
the stream.

## Cross-references

- `spec/01-lexical.md` §1.4.2, §1.4.5, §1.7 — operator symbols, colon-prefixed symbols and atom precedence.
- `design/arch/interfaces.md` §"Reader Output" — the `Sexp` carrier and its variants.
- `design/frontend/enforcement-matrices.md` §3 — the dangling-qualifier rejects.
- `design/frontend/annotation-and-declaration-shape.md` §2 — the read-time annotation fold.
