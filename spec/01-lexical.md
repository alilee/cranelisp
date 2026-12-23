# 1. Lexical Structure
<!-- coverage: [S131 — rollup of children: §1.4 and §1.6 are partial] -->

This section defines the lexical grammar of Cranelisp — the rules for converting source text into tokens.

## 1.1 Source Encoding
<!-- coverage: [Tested tests/spec_12_runtime::string_utf8_source_encoding_accepted] -->

Source text MUST be valid UTF-8.

## 1.2 Whitespace and Comments
<!-- coverage: [Tested] -->

Whitespace separates tokens but is otherwise insignificant. The following are whitespace:

- Space (U+0020)
- Tab (U+0009)
- Newline (U+000A)
- Carriage return (U+000D)
- Comma (U+002C) — commas are whitespace, following Clojure convention [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_commas_are_whitespace]

```ebnf
ws        = (ws_char | comment)*
ws_char   = ' ' | '\t' | '\n' | '\r' | ','
comment   = ';' [^ '\n']* ('\n' | EOF)
```

Line comments begin with `;` and extend to the end of the line (or end of input). [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_with_comment]

```clojure
; this is a comment
(+ 1 2)   ; inline comment
[1, 2, 3] ; commas are whitespace, equivalent to [1 2 3]
```

> **Note (leading comment block — module preamble).** Comments are ordinarily insignificant. One position is an exception: a **contiguous `;;` comment block at the very top of a file**, running up to the first form, has the **module preamble** role (§8.16) — file-header documentation for the module as a whole. The reader does not discard it; it is preserved via `Sexp::Comment` (added Sprint 24) and surfaced so the frontend can associate the captured text with the module. A blank line breaks the leading block, and comments after the first form are ordinary comments. This is purely positional — the lexer treats the tokens as ordinary line comments; §8.16 assigns the role.

## 1.3 Literals
<!-- coverage: [Tested] -->

### 1.3.1 Integer Literals
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_integer_literal] -->

```ebnf
integer   = '+' digit+
          | '-'? digit+
digit     = '0' | '1' | ... | '9'
```

Integer literals represent signed 64-bit integers. The range is -2^63 to 2^63 - 1. A leading `+` sign is permitted. A leading `-` sign indicates a negative value.

```clojure
42        ; positive integer
-7        ; negative integer
+3        ; explicit positive
0         ; zero
```

Note: The parser attempts integer before operator, so `-3` is parsed as the integer negative three, not the operator `-` followed by `3`.

### 1.3.2 Float Literals
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_float_literal] -->

```ebnf
float     = '-'? digit+ '.' digit+
```

Float literals represent IEEE 754 double-precision (64-bit) floating-point numbers. Both the integer and fractional parts are required — `.5` and `3.` are not valid.

```clojure
3.14      ; positive float
-0.5      ; negative float
0.0       ; zero as float
```

Note: The parser attempts float before integer, so `3.14` is parsed as a float, not the integer `3` followed by `.14`.

### 1.3.3 Boolean Literals
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_true] -->

```ebnf
boolean   = 'true' !symbol_char
          | 'false' !symbol_char
```

The keywords `true` and `false` are boolean literals. They MUST NOT be followed by a symbol character — `trueness` is a symbol, not a boolean. [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_true_prefix_is_symbol]

### 1.3.4 String Literals
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_string] -->

```ebnf
string    = '"' string_char* '"'
string_char = '\\n'             ; newline (U+000A)
            | '\\t'             ; tab (U+0009)
            | '\\\\'            ; backslash (U+005C)
            | '\\"'             ; double quote (U+0022)
            | [^ '"' | '\\']   ; any character except quote or backslash
```

String literals are enclosed in double quotes. The following escape sequences are recognized:

| Escape | Character |
|---|---|
| `\n` | Newline (U+000A) [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_string_escapes] |
| `\t` | Tab (U+0009) |
| `\\` | Backslash |
| `\"` | Double quote [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_string_escaped_quote] |

```clojure
"hello"           ; simple string
"line1\nline2"    ; string with newline
"she said \"hi\"" ; escaped quotes
""                ; empty string
```

> **Note (leading-string roles).** A bare string literal is lexically a single token wherever it appears; its *role* is positional. As the leading form of a definition it is a docstring (§5.12); elsewhere it is an ordinary string value. The lexer does not distinguish these — the position does. (The **module preamble** (§8.16) is *not* a leading string literal — it is the contiguous leading `;;` comment block at the head of a file; see the comment note in §1.2.)

## 1.4 Symbols
<!-- coverage: [S131 — rollup of children: §1.4.8 is partial; the others are covered as annotated] -->

### 1.4.1 Simple Symbols
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_simple_symbol, Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_symbol_with_interior_arrow, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_symbol_with_interior_arrow_minimal, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_symbol_with_interior_le, tests/spec_05_definitions.rs::defn_name_with_arrow_in_symbol_parses] -->

```ebnf
symbol         = symbol_start (symbol_char | interior_op_run)*
symbol_start   = 'a'-'z' | 'A'-'Z' | '_'
symbol_char    = 'a'-'z' | 'A'-'Z' | '0'-'9' | '_' | '-' | '?' | '!'
interior_op    = '+' | '*' | '=' | '<' | '>'
interior_op_run = interior_op+ &symbol_char    (* absorbed only when followed by a symbol_char *)
```

Symbols are identifiers. They start with a letter or underscore, followed by any combination of letters, digits, underscores, hyphens, question marks, and exclamation marks.

```clojure
foo           ; simple symbol
my-func       ; hyphens allowed
empty?        ; question mark allowed
do!           ; exclamation mark allowed
_private      ; underscore start
Point         ; uppercase (typically types/constructors)
```

**Interior operator characters.** A symbol that has already started (with `symbol_start`) MAY contain a run of operator characters from the set `interior_op` (`+ * = < >`) **when that run is immediately followed by another `symbol_char`** — the run is then *interior* to the symbol and absorbed into the token. A run of operator characters at the **end** of an identifier (a *trailing* run, with no following `symbol_char`) is NOT absorbed: it is left for the operator reader and tokenizes as a separate operator symbol (§1.4.2). The hyphen, `?`, and `!` are already `symbol_char` and need no special treatment; the qualifier `/` (§1.4.3) and the dot `.` (§1.4.4) are structurally significant and are NEVER absorbed as interior operator characters.

```clojure
char->digit   ; ONE symbol — the interior `->` run is followed by `digit`
a->b          ; ONE symbol — minimal interior-operator form
clamp<=hi     ; ONE symbol — interior `<=` run followed by `hi`
(-> x f)      ; the head is the standalone `->` threading operator (§1.4.2),
              ;   not a symbol — `->` has no following symbol_char
a <= b        ; THREE tokens — `a`, the operator `<=`, and `b`
foo ->        ; TWO tokens — symbol `foo` then the trailing operator `->`
```

A token whose FIRST character is an operator character is an operator symbol (§1.4.2), never a simple symbol — interior absorption applies only after a `symbol_start` has begun the token.

### 1.4.2 Operator Symbols
<!-- coverage: [Tested+Neg crates/cranelisp-frontend/src/reader/tests.rs::test_parse_operator_plus, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_operator_less_equal, crates/cranelisp-frontend/src/reader/tests.rs::test_operator_run_followed_by_digit_rejects_for_every_entry, crates/cranelisp-frontend/src/reader/tests.rs::test_signed_numbers_and_spaced_operator_runs_unchanged, crates/cranelisp-frontend/src/reader/tests.rs::test_symbol_then_standalone_arrow_not_merged, crates/cranelisp-frontend/src/reader/tests.rs::test_threading_arrow_head_still_standalone, tests/spec_07_traits::s126_operator_global_value_all_ten_spellings_call_own_body, tests/spec_07_traits::s126_operator_global_direct_call_control — an operator run reads as one symbol, a run followed by a digit is refused at the run while a signed number still reads as a number, and a trailing run is standalone; for the note, an operator-spelled global resolves to its own body in call and value position, so the spelling selects no mechanism] -->

```ebnf
operator_symbol = operator_char+ !digit
operator_char   = '+' | '-' | '*' | '/' | '=' | '<' | '>'
```

Operator symbols are sequences of operator characters. They MUST NOT be immediately followed by a digit — this prevents `-3` from being parsed as the operator `-` followed by `3`.

An operator run is a *standalone* operator symbol whenever it is not interior to an alphabetic-started identifier (see §1.4.1) — i.e. when it does not directly follow a `symbol_start`-begun token body, or when it is a trailing run not followed by a `symbol_char`. Thus `->` in `(-> x f)` is the threading operator, `<=` in `a <= b` is the comparison operator, and the trailing `->` in `foo ->` is a separate operator token, even though the same characters appear interior to `char->digit` and `clamp<=hi`.

```clojure
+             ; addition
<=            ; less-or-equal
->            ; arrow (used in threading macros)
->>           ; thread-last
**            ; user-defined operator
```

Note: Operator symbols are ordinary symbols. Their use as trait methods, plain functions or other bindings is a library or developer choice; their spelling does not select a resolution or dispatch mechanism.

### 1.4.3 Qualified Symbols
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_qualified_symbol] -->

```ebnf
qualified_symbol = module_path '/' local_name

module_path      = segment ('.' segment)*
segment          = symbol_start symbol_char*

local_name       = symbol_start symbol_char* '.' (symbol_char+ | operator_char+)
                 | symbol_start symbol_char*
                 | operator_char+
```

Qualified symbols reference a name in a specific module. The module path and local name are separated by `/`. A qualified symbol contains **exactly one** `/`; `module_path` is the dot-separated form on the left side of the `/`, and `local_name` is the single (possibly dotted or operator) symbol on the right.

```clojure
math/sin          ; function 'sin' in module 'math'
core.io/pure      ; function 'pure' in module 'core.io'
math/+            ; operator '+' in module 'math'
option/Option.Some ; dotted name in module 'option'
```

Module aliases (from aliased imports per §8.3.4 and module mounts on export per §8.4.4) substitute **within `module_path`** — i.e., on dot-separated segments to the left of the single `/`. There is no two-slash notation: writing `A/str/foo` to mean "module `A`'s `str` alias, name `foo`" is a syntax error. The correct form is `A.str/foo`, where `str` is a segment of `module_path` that the resolver replaces via `A`'s alias table during resolution (see §8.6.6).

### 1.4.4 Dotted Symbols
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_dotted_symbol] -->

```ebnf
dotted_symbol = symbol_start symbol_char* '.' (symbol_char+ | operator_char+)
```

Dotted symbols access a member of a type or trait.

```clojure
Option.Some       ; constructor 'Some' of type 'Option'
Display.show      ; method 'show' of trait 'Display'
Num.+             ; operator '+' of trait 'Num'
```

### 1.4.5 Colon-Prefixed Symbols
<!-- coverage: [Tested+Neg crates/cranelisp-frontend/src/reader/tests.rs::test_parse_colon_prefix, crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_rejects_dangling_delimiters_at_introducer] -->

```ebnf
colon_prefix = ':' symbol_start symbol_char*
colon_bare   = ':' !symbol_char
```

Colon-prefixed symbols are used for type annotations. A bare colon `:` (not immediately followed by a symbol character) is the same annotation introducer whose type form follows either parenthesised (`:(Fn [a] a)`) or separated from the colon by whitespace (`: Int`, see the S114 note below). [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_compound_type_annotation, crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_handles_compound_spaced_quoted_and_full_span_forms]

```clojure
:Int              ; type annotation
:Num              ; trait constraint
:Display          ; trait constraint
:                 ; bare colon — annotation introducer for a parenthesised or whitespace-separated type form
```

> **Normative note (annotation introducer).** A `colon_prefix` token (`:Int`) is an **annotation introducer**, not a variable reference. It is valid only as the head of an `annotate_expr` (§2.3.8), where it **binds the immediately-following form**. A `colon_prefix` is never a standalone atom or variable reference, and a `colon_prefix` with **no following form** is a parse error (`annotation missing expression`). This holds in every expression position, including as the leading element of a parenthesized list — there the `colon_prefix` annotates only the single following element, and the list is the application of that one annotated element. (Since the 2026-07-21 ruling below, "never a standalone atom" holds in **every** position, not only expression positions, and is structural: see the read-time-fold note.)

> **Normative note (`:` is a `^`-style reader macro; user ruling 2026-07-20). [S114]** The annotation `:` is a **reader macro in the manner of Clojure's `^` type hint**: it **binds the immediately-following form**, and — like `^`, whose reader recursively reads the next form — **whitespace between `:` and that form is permitted**. `: Int` ≡ `:Int`, and `: (Fn [a] a)` ≡ `:(Fn [a] a)`. The bound form **MUST be a type expression** (§2.4); `:` is **not** a keyword constructor (it does not mint a Clojure-style keyword value) and **not** a typed-racket-style `:` declaration form. A **dangling qualifier** in the bound form — `:foo/`, `:a.b/` (a module path with an empty local half, §8.5.1) — is a **located compile-time error** at the offending token; it does **not** silently degrade to `:foo` / `:a.b`. [S114]

> **Normative note (the fold happens at READ time; user ruling 2026-07-21). [S115]** `:Type <form>` is folded by the **reader**, not by a later pass: reading `:` and its two halves produces **one structural annotated node** in the read tree —
>
> ```ebnf
> annotated_form = (colon_prefix | colon_bare) type_form form
> ```
>
> — whose first child is the type form (the annotation half, with the colon itself **not** part of that child: `:Int` yields the plain symbol `Int`, `:(Fn [a] a)` yields the plain list) and whose second child is the annotated subject. Because the fold is a reader rule over the recursive read of a form, it applies in **every** position that reads forms, with no per-position exception:
>
> - expression positions (top level, list interiors, bracket interiors — `[:Int x :Int y]` reads as **two** annotated elements);
> - **macro-argument position** — a macro call's argument list is read like any other list, so `(def x :Int 5)` presents the macro **two** arguments (`x`, and the annotated `5`) and its arity matches what the user wrote (§9.1);
> - **quoted and quasiquoted data** — the fold precedes quote handling, so `'(:Int 5)` is a quotation of the annotated node, and a `~`-unquote may occupy either half.
>
> Consequences pinned by this ruling:
>
> - **"Never a standalone atom" now holds unconditionally.** There is no position — expression, quoted, or macro-argument — in which the annotation introducer survives as a bare atom. The invariant is structural, not a rule to be re-checked per position.
> - **Nesting is chaining.** `:A :B x` reads as the annotation `A` over the annotation `B` over `x` (stacked bounds, §3.9.3) — a nested chain, not a flat run.
> - **A trailing introducer is a located READER error** — an introducer with nothing to bind (at end of input, before a closing `)`/`]`, or as the sole remainder of a REPL line) is reported with the message **`annotation missing expression`** (wording unchanged from the parse-error formulation above; only the reporting site moves earlier).
> - **`~@` is not a legal half.** Unquote-splicing produces zero or more forms into a list context, while each half of the node is exactly one form; `~@` written directly as either half is a **located error**.
> - **The type-expression requirement is unchanged and is still checked after reading.** The reader folds structurally whatever follows the introducer; that the annotation half must be a type expression (§2.4) — so `:5 x` is rejected — remains a located error at the type-expression seam, not a reader error.
>
> The annotation is never carried as out-of-band metadata: an annotation **asserts** a type (§2.3.8), so it must be visible in the tree that macros and the type checker both see; a side-channel that could be silently dropped was explicitly rejected. Implementation contract: `design/arch/annotated-sexp-node.md`.

### 1.4.6 Gensym Symbols
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_gensym_shorthand, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_gensym_shorthand_in_list — the lexical form] [Tested+Neg tests/spec_09_macros::s130_hy1_generated_name_outside_a_macro_body_is_refused, tests/spec_09_macros::s130_hy1_recursive_macro_keeps_each_accumulator — where it is legal and which name it gives, §9.8.1] -->

```ebnf
gensym_symbol = symbol_start symbol_char* '#'
```

Symbols ending in `#` are auto-gensym symbols, used inside the quasiquote
templates of a macro to generate names. §9.8.1 states where they are legal and
which name each one gives.

```clojure
(defmacro answer [] `(let [x# 42] x#))  ; both x# give the same name
```

### 1.4.7 Percent Parameters
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_percent_param_bare — token reading and bare-`%` normalisation only; use inside `#(…)` is pending with the §1.6 `#(body)` row] -->

```ebnf
percent_param = '%' ('1'-'9')?
```

Percent parameters (`%`, `%1`-`%9`) are used inside anonymous function shorthand `#(...)` to refer to positional arguments. Bare `%` is equivalent to `%1`.

### 1.4.8 Ampersand
<!-- coverage: [S122 — partial: both spellings reading as the one rest-marker symbol `&rest` are covered by crates/cranelisp-frontend/src/reader/tests.rs::test_parse_ampersand, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_ampersand_with_space, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_ampersand_in_bracket; the nameless-`&` error is covered at top level only by crates/cranelisp-frontend/src/reader/tests.rs::test_parse_ampersand_needs_name; the exclusion of `&` from identifiers written in source, and the `(SexpSym "&rest")` value in quoted data and macro arguments, have no committed evidence] -->

```ebnf
ampersand = '&' ws symbol    (* one rest-marker form; ws may be empty *)
```

The ampersand `&` is a reserved character. It is not a symbol character: no identifier written in source (§1.4.1–§1.4.6) contains `&`.

`&` introduces a **rest marker**, which marks the rest parameter in macro parameter lists (§9.2.2). The rest parameter's name, a simple symbol (§1.4.1), follows the `&` either immediately or after whitespace, so `&rest` and `& rest` are equivalent spellings. Either spelling reads as **one** form, not an `&` followed by a separate name: a symbol whose name is `&` immediately followed by the parameter name. `[x & rest]` and `[x &rest]` each read as a bracket of two forms, `x` and the rest marker `&rest`.

The rest marker is read the same way wherever it occurs, including inside quoted data and macro arguments; as a `Sexp` value it is `(SexpSym "&rest")` (§9.1.2). This symbol name is the marker's payload, produced by the reader from a reserved `&` and a name; it does not make `&` legal in identifiers written in source.

A `&` with no parameter name after it is an error.

### 1.4.9 Names Introduced by Definitions
<!-- coverage: [Tested+Neg tests/spec_02_grammar::s130_dn8_type_constructor_and_trait_refusals_show_the_name, crates/cranelisp-frontend/src/ast_builder/definition_name_tests.rs::every_definition_head_refuses_an_unspellable_name, crates/cranelisp-frontend/src/module_extract/tests.rs::a_declared_module_name_is_a_simple_symbol, src/session_v4/cached_start_tests.rs::a_macro_call_cannot_define_a_name_source_cannot_spell — written and macro-made; field, method and module names by unit] -->

Every name introduced by a definition, whether written in source or produced
by a macro, MUST be one that source can spell under §1.4 in that position.
This applies to function, type, constructor, field, trait, method, macro and
module names. If a name does not satisfy this rule, the compiler MUST refuse
the definition with an error that shows the name and MUST retain nothing of
that definition. Auto-gensym names (§9.8.1) are unaffected.

## 1.5 Delimiters
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_bracket] -->

```ebnf
open_paren    = '('
close_paren   = ')'
open_bracket  = '['
close_bracket = ']'
```

Parentheses delimit lists (function calls, special forms). Square brackets delimit parameter lists, binding lists, match arms, field definitions, and vector literals.

## 1.6 Reader Macros
<!-- coverage: [S122 — rollup of children: the `#(body)` row is pending; the quote, quasiquote, unquote and unquote-splicing rows are covered] -->

```ebnf
quote            = "'" form
quasiquote       = '`' form
unquote_splicing = '~@' form
unquote          = '~' form
anon_fn          = '#(' ws form* ws ')'
```

`#io` and `#closure` are display-only markers (§12.9.1). The reader MUST reject them as input.

Reader macros are syntactic sugar processed during parsing:

- `'form` expands to `(quote form)` — produces an `Sexp` value at runtime [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_quote]
- `` `form `` expands to `(quasiquote form)` [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_quasiquote]
- `~form` expands to `(unquote form)` [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_unquote]
- `~@form` expands to `(unquote-splicing form)` [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_unquote_splicing]
- `#(body)` expands to `(fn [%1 %2 ... %N] (body))` — anonymous function shorthand [S122 — reader recognition only: crates/cranelisp-frontend/src/reader/tests.rs::test_parse_anon_fn reads `#(…)` as `(anon-fn (…))`; the expansion to a `fn` form is unevidenced and crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_anon_fn pins the form as rejected "not yet supported"]

The `quote` form converts its argument to an `Sexp` value. `'foo` produces `(SexpSym "foo")`, `'42` produces `(SexpInt 42)`, `'(+ 1 2)` produces `(SexpList ...)`.

The anonymous function `#(...)` scans the body for `%`, `%1`-`%9` references, normalizes bare `%` to `%1`, finds the maximum param index N, and wraps the body as `(fn [%1 %2 ... %N] (body))`. If no percent params are found, it produces a zero-arg function.

Note: Quote (`'`) MUST be tried before quasiquote (`` ` ``). Unquote-splicing (`~@`) MUST be tried before unquote (`~`). Anonymous function (`#(`) MUST be tried before list (`(`). These orderings resolve ambiguity for overlapping prefixes.

## 1.7 Token Precedence
<!-- coverage: [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_negative_three_standalone] -->

When multiple token rules could match at a given position, the parser MUST try them in the following order:

1. Float literal (before integer, to capture the decimal point)
2. Integer literal (before operator, so `-3` is an integer) [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_negative_three_standalone]
3. Boolean literal
4. String literal
5. Colon-prefixed symbol
6. Bare colon
7. Ampersand
8. Qualified symbol (before dotted, since qualified contains `/`)
9. Dotted symbol (before simple symbol, since dotted is longer)
10. Gensym symbol (before simple symbol, since gensym includes trailing `#`)
11. Percent parameter (before operator, since `%` is not an operator char)
12. Operator symbol
13. Simple symbol

This ordering ensures that longer matches take priority and that ambiguous cases like `-3` (integer, not operator) and `true` (boolean, not symbol) are resolved correctly.

## 1.8 Forms
<!-- coverage: [Tested+Neg crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_is_recursive_and_stacks, crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_rejects_dangling_delimiters_at_introducer, crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_handles_compound_spaced_quoted_and_full_span_forms, crates/cranelisp-frontend/src/reader/tests.rs::test_parse_multiple_forms] -->

A **form** is the basic unit of Cranelisp syntax:

```ebnf
form    = ws (quote | quasiquote | unquote_splicing | unquote
            | annotated_form
            | anon_fn | list | bracket | atom) ws

list    = '(' ws form* ws ')'
bracket = '[' ws form* ws ']'

(* the read-time annotation fold, §1.4.5 — the introducer and its two
   halves become ONE form; it is not an atom *)
annotated_form = (colon_prefix | colon_bare) ws form ws form

atom    = float | integer | boolean | string
        | ampersand
        | qualified_symbol | dotted_symbol
        | gensym_symbol | percent_param
        | operator_symbol | symbol

program = ws form* ws
```

A program is a sequence of zero or more forms separated by whitespace. Each form is either an atom (literal or symbol), a parenthesized list, a bracketed list, an annotated form, or a reader macro expansion. **`colon_prefix`/`colon_bare` are no longer `atom` alternatives [S115]** — a colon introducer only ever occurs as the head of an `annotated_form` (§1.4.5, the 2026-07-21 read-time-fold ruling), so "an annotation introducer is never a standalone atom" is a property of this grammar rather than a rule checked afterwards. In `annotated_form` the first `form` is the annotation half (required to be a type expression, §2.4, checked after reading) and the second is the annotated subject. [Tested crates/cranelisp-frontend/src/reader/tests.rs::test_parse_multiple_forms]
