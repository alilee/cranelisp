# 2. Grammar
<!-- coverage: [S10] -->

This section defines the syntactic grammar of Cranelisp -- how S-expression trees (as defined in [1. Lexical Structure](01-lexical.md)) are interpreted as language constructs. The lexical grammar produces a tree of forms (atoms, lists, brackets); the syntactic grammar assigns meaning to those trees.

Throughout this section, EBNF non-terminals in `UPPER_CASE` refer to lexical tokens from Section 1. Non-terminals in `lower_case` are syntactic grammar rules defined here. The notation `(...)` denotes a parenthesized list form, `[...]` denotes a bracket form.

## 2.1 Program Structure
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_repl_expression] -->

A Cranelisp program is a sequence of top-level forms:

```ebnf
program      = top_level*
```

Top-level forms are processed in three phases:

1. **Module phase**: `mod`, `import`, `export`, and `platform` declarations are extracted and processed before any other compilation occurs.
2. **Macro phase**: `defmacro` and `defmacro-` forms are compiled and executed; macro calls are expanded. `begin` forms are flattened into the surrounding top-level sequence. At the REPL, a user-authored `(begin form₁ ... formN)` at top level marks an atomic cluster of forms to be processed together -- see [§5.13.2](05-definitions.md#5132-repl-input-boundary-and-begin-clusters).
3. **AST phase**: The remaining forms (`defn`, `deftype`, `deftrait`, `impl`) are converted to abstract syntax tree nodes.

The implementation MUST process these phases in order: module declarations before macro expansion, and macro expansion before AST construction. Forms from one phase MUST NOT appear in a later phase -- for example, a `mod` or `import` form that survives to the AST phase is an error.

### Batch Mode
<!-- coverage: [Tested+Neg tests/spec_10_io.rs::batch_main_pure_int_return_is_rejected] -->

In batch mode (`--run`), the program MUST define a function named `main` that takes no parameters and returns a value of type `IO _`. Execution begins by calling `main`.

```clojure
(defn main []
  (print "hello world"))
```

### Interactive Mode
<!-- coverage: [Tested tests/repl_introspection::display_int_result] -->

In interactive mode (REPL), top-level expressions are permitted in addition to definitions:

```ebnf
top_level   += expr                    (* interactive mode only *)
```

A top-level expression routes through the full `expr` production of §2.3 — which **includes `annotate_expr`**. A leading `:Type` at top level is therefore the annotation introducer of an `annotate_expr` binding the following form (§2.3.8); it is NOT parsed as a `var_ref`. Each expression is evaluated and its type and value are displayed. See [12. Runtime Model](12-runtime.md) for REPL semantics.

## 2.2 Top-Level Forms
<!-- coverage: [Tested tests/spec_platforms::platform_print_via_test_capture, tests/spec_06_pattern_matching::nested_match_in_arm_body, tests/spec_05_definitions::deftrait_impl_and_dispatch] -->

```ebnf
top_level    = defn_form
             | deftype_form
             | deftrait_form
             | impl_form
             | defmacro_form      (* handled in macro phase *)
             | mod_form           (* handled in module phase *)
             | import_form        (* handled in module phase *)
             | export_form        (* handled in module phase *)
             | platform_form      (* handled in module phase *)
```

Note: `const`, `const-`, `def`, and `def-` are optional library macros. They are not primitive syntactic forms and are not described here. See [Section 9.10](09-macros.md#910-example-prelude-macros) for non-normative definitions and expansions.

### 2.2.1 `defn` -- Function Definition
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_defn] -->

```ebnf
defn_form    = '(' defn_kw name docstring? single_sig ')'
             | '(' defn_kw name docstring? multi_sig ')'

defn_kw      = 'defn' | 'defn-'

single_sig   = param_list expr

multi_sig    = variant variant+

variant      = '(' param_list expr ')'
```

A `defn` form defines a named function. The `defn-` variant defines a module-private function (see Section 2.6).

**Single-signature form**: The parameter list is followed by a single body expression.

```clojure
(defn square [x] (* x x))

(defn greet [name]
  (str-concat "Hello, " name))
```

**Multi-signature form**: Multiple `(param_list body)` variants enable dispatch on argument count and types. When the first element after the name (or docstring) is a parenthesized list (not a bracket), the multi-signature form is assumed. There MUST be at least two variants.

```clojure
(defn add
  ([x y] (+ x y))
  ([x y z] (+ (+ x y) z)))
```

An optional docstring MAY appear between the name and the parameter list (single-sig) or the first variant (multi-sig). See Section 2.7.

```clojure
(defn inc "Increment by one" [:Int x] (+ x 1))

(defn add "Addition with 2 or 3 args"
  ([x y] (+ x y))
  ([x y z] (+ (+ x y) z)))
```

### 2.2.2 `deftype` -- Algebraic Data Type Definition
<!-- coverage: [S130 — partial: the opaque type's name written outside its module is uncovered; its cell is allocated, red, and is not built in S130 (condition 97, cell G1; S130 evidence delta §6.20); otherwise Tested+Neg tests/deftype_constructor_form_rulings_s116.rs::deftype_content_free_paren_constructor_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_empty_field_list_arm_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_nullary_constructor_sharing_type_name_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_documented_nullary_sharing_type_name_rejected_neg, tests/deftype_constructor_form_rulings_s116.rs::deftype_unit_zero_field_product_control_green, tests/deftype_constructor_form_rulings_s116.rs::deftype_documented_nullary_control_green] -->

```ebnf
deftype_form = '(' deftype_kw type_head docstring? type_body ')'

deftype_kw   = 'deftype' | 'deftype-'

type_head    = TYPE_NAME
             | '(' TYPE_NAME type_param+ ')'

type_param   = SYMBOL                   (* lowercase *)

type_body    = product_body
             | sum_body

product_body = field_list

sum_body     = constructor_def+

constructor_def
             = CONSTRUCTOR_NAME                    (* nullary — bare name *)
             | '(' CONSTRUCTOR_NAME ( docstring ctor_fields? | ctor_fields ) ')'
                                                   (* parens require content: a docstring,
                                                      a field list, or both — §5.2.2 *)

field_list   = '[' field_def* ']'                 (* product body: zero fields legal (unit) *)
ctor_fields  = '[' field_def+ ']'                 (* constructor arm: at least one field — §5.2.2 *)

field_def    = annotation SYMBOL                  (* :Type field-name *)
```

The `deftype` form defines an algebraic data type (ADT). The `deftype-` variant leaves the type name publicly nameable while making its constructors and generated product accessors private, as defined in [§5.2](05-definitions.md#52-type-definition-deftype--deftype-).

The **type head** is either a bare type name, which declares a monomorphic type, or a parenthesized name followed by the polymorphic type's complete ordered parameter list. Type names MUST start with an uppercase letter. Type parameters MUST be lowercase symbols.

**Field types and polymorphic parameters are explicit. [Tested+Neg tests/spec_05_definitions::deftype_omitted_field_types_rejected_without_partial_registration_neg, tests/spec_05_definitions::deftype_bare_head_rejects_undeclared_field_type_variable_neg, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_deftype_product]** Every field MUST be written as `:Type name`. A field name without a preceding type annotation is a syntax error located at that field name, under either form of `type_head`. Every type variable used in a field type MUST name a parameter declared by the parenthesized type head; a bare type head declares no type variables. Fields never introduce or infer type parameters. See §5.2.4.

The **type body** takes one of two forms:

**Product type**: A single field list defines a product type. The type name is used as the sole constructor name.

```clojure
(deftype Point [:Int x :Int y])

(deftype (Pair a b) [:a first :b second])
```

The field list MAY be empty: `(deftype Unit [])` is the **unit type**, the degenerate zero-field case of this same production (§5.2.1). Note that `type_body` is **not** optional — `(deftype Unit)` is a parse error, and deliberately so (§5.2.1). [S115]

**Sum type**: One or more constructor definitions define a sum type. Each constructor is either a bare uppercase symbol (nullary/enum variant) or a parenthesized form carrying a docstring, a field list, or both.

**Parentheses on a constructor require content. [S115]** The parenthesized arm above admits no empty spelling: `'(' CONSTRUCTOR_NAME ')'` — parens with neither a docstring nor a field list — is a **parse error**, as is `()`. If a constructor is written in brackets it is because it takes parameters and/or carries a docstring; without either, the brackets are illegal and the constructor MUST be written as a bare name (user ruling 2026-07-21). So `(deftype Color (Red) Green Blue)` and `(deftype (Maybe a) (Nothing) (Just [:a val]))` are parse errors; write `Red` and `Nothing` bare. This is the definition-position instance of the one principle that governs `(Ctor)` everywhere — a nullary constructor is a **value**, and no position spells it `(Ctor)` (§5.2.2). A **documented** nullary keeps its parens, because the docstring is the content: `(deftype Signal (Ping "a documented nullary") Pong)` is legal and is the only spelling for a documented nullary constructor. This confirms, rather than softens, the prose at §5.2.2 — the grammar was the thing out of step.

**A constructor arm's field list requires at least one field. [S115]** The arm uses `ctor_fields` (`field_def+`), not `field_list`: the empty `(deftype Something (Unit []))` — an empty bracket pair inside an arm — is a **parse error**, because the bare name already spells a nullary variant, so the empty field list is redundant. An empty field list is legal **only** in product position (`product_body = field_list`, the unit type `(deftype Unit [])`, §5.2.1). This is the grammar half of §5.2.2, *An empty field list is legal only in product position*. [S115]

One further, **non-context-free** restriction rides on top of these and is stated where it can be checked: a **nullary constructor MUST NOT repeat its type's name**, so `(deftype Flag Flag)` — and the documented same-name `(deftype Flag (Flag "doc"))`, since a docstring does not rescue it — are illegal even though the grammar above admits them; a type with one valueless inhabitant is written as the zero-field product `(deftype Unit [])` ([§5.2.1](05-definitions.md#521-product-type-single-constructor), [§5.2.2](05-definitions.md#522-sum-type-multiple-constructors)). [S115]

```clojure
;; Enum (all nullary)
(deftype Color Red Green Blue)

;; Sum with data constructors
(deftype (Option a)
  None
  (Some [:a val]))

;; Mixed nullary and data constructors
(deftype (Result a b)
  (Ok "Success value" [:a val])
  (Err "Error value" [:b err]))
```

An optional docstring MAY appear between the type head and the type body:

```clojure
(deftype (Option a) "A value that may or may not be present"
  None
  (Some [:a val]))
```

Constructors in a sum type MAY also have docstrings:

```clojure
(deftype (Result a b)
  (Ok "The success case" [:a val])
  (Err "The error case" [:b err]))
```

### 2.2.3 `deftrait` -- Trait Declaration
<!-- coverage: [Tested+Neg tests/spec_07_traits::user_trait_simple, tests/spec_07_traits::hkt_deftrait_declaration_with_type_constructor_parameter_succeeds, tests/spec_07_traits::deftrait_qualified_bare_head_rejected_binder_neg, tests/spec_07_traits::deftrait_qualified_parenthesized_head_rejected_binder_neg — a bare head and a head with one constructor parameter, the binder refusals, and the refusal of a second parameter: tests/spec_07_traits::s124_deftrait_second_parameter_located_parse_error_neg; the impl-fixed trait variable: Tested+Neg tests/s127_impl_fixed::impl_fixed_declaration_accepted] -->

```ebnf
deftrait_form   = '(' deftrait_kw trait_head docstring? method_sig* ')'

deftrait_kw     = 'deftrait' | 'deftrait-'

trait_head      = trait_binder
                | '(' trait_binder type_param ')'
                | '(' trait_binder '[' type_param ']' ')'

trait_binder    = TRAIT_NAME
                  (* bare uppercase name only; no module qualifier *)

method_sig      = '(' method_name docstring? '[' param* ']' ( type_expr | expr ) ')'
                  (* trailing type_expr => required method; any other expr => default
                     method (§7.1, §7.1.5). Discriminated at resolution, not parse. *)

param           = annotation SYMBOL          (* typed parameter *)
                | SYMBOL                      (* bare -- implementing type *)
```

The `deftrait` form declares a trait -- a named collection of method signatures. The `deftrait-` variant makes it module-private. All methods use named parameters in brackets.

The **trait head is a declaration binder**, not a reference. It is either a
bare name (for simple traits), a parenthesized bare name with one type constructor
parameter (for higher-kinded traits), or `(Trait [a])` with an impl-fixed
variable as specified by §7.1. [S127] `trait_binder` MUST be an uppercase
**unqualified** name: a module-qualified spelling such as `fmt/Display` or
`(fmt/Functor f)` is a compile-time error. Trait names MUST start with an
uppercase letter. This bare-only declaration rule is distinct from the
`trait_ref` accepted by `impl` below.

**Simple traits**: Bare (unannotated) parameter names default to the implementing type. `self` (lowercase) in return type position refers to the implementing type. A method signature has exactly **one** element after the parameter bracket: a **type expression** makes the method **required**, any other **expression** makes it a **default** method whose type is inferred from that body. There is no three-element `[params] ret_type body` form; to pin a default's type, annotate its body (`:Bool (not (> a b))`). See [§7.1](07-traits.md#71-trait-declaration). [S115]

```clojure
(deftrait Display
  (show [x] String))

(deftrait Eq
  (= [a b] Bool))

(deftrait Ord
  (< [a b] Bool)
  (> [a b] Bool)
  (<= [a b] (not (> a b)))
  (>= [a b] (not (< a b))))
```

**Higher-kinded traits**: A single explicit type constructor parameter enables abstraction over parameterized types. The lowercase parameter represents a type constructor (e.g., `f` in `(Functor f)` ranges over `Option`, `List`, etc.).

```clojure
(deftrait (Functor f)
  (fmap [:(Fn [a] b) f :(f a) x] (f b)))
```

An optional docstring MAY appear between the trait head and the method signatures. Individual methods MAY also have docstrings:

```clojure
(deftrait Display "Convert a value to its string representation"
  (show "Return the string form of a value" [x] String))
```

### 2.2.4 `impl` -- Trait Implementation
<!-- coverage: [Tested+Neg tests/spec_07_traits::user_trait_simple, tests/spec_07_traits::qualified_impl_trait_reference_resolves_canonical_home_and_dispatches, tests/spec_07_traits::qualified_impl_trait_reference_neg_does_not_mint_written_qualifier_into_method_name, tests/spec_07_traits::qualified_hkt_impl_trait_reference_resolves_canonical_home_and_dispatches] -->

```ebnf
impl_form    = '(' 'impl' impl_head impl_target impl_method* ')'

impl_head    = trait_ref
             | '(' trait_ref type_param ')'

trait_ref    = TRAIT_NAME
             | MODULE_PATH '/' TRAIT_NAME

impl_target  = conventional_target
             | hkt_target

conventional_target = TYPE_NAME                       (* simple: Int, Bool *)
                    | '(' TYPE_NAME impl_type_arg+ ')' (* parameterized *)

impl_type_arg = TYPE_NAME                             (* concrete arg *)
              | SYMBOL                                 (* type variable *)
              | annotation SYMBOL                      (* constrained type var *)

hkt_target    = '(' trait_ref con_target ')'           (* trait-constructor pairing *)

con_target    = TYPE_NAME
                (* bare type constructor only; no module qualifier or application *)

impl_method  = '(' 'defn' name docstring? param_list expr ')'
```

The `impl` form provides method bodies for a trait on a specific type. There is
no private variant of `impl` -- implementations are always public. Its trait
position is a **reference**, not a binder: `trait_ref` accepts either a bare
trait name in scope (`Display`) or a module-qualified trait name
(`text.display/Display`). Both forms resolve under the ordinary module-reference
rules (§8.5) and denote the resolved trait identity. This does not relax
`deftrait`: the name introduced by a trait declaration remains a bare-only
`trait_binder`.

**Concrete implementations**: The target is a concrete type or a concrete instantiation of a parameterized type.

```clojure
(impl Display Int
  (defn show [x] (int-to-string x)))

(impl Display (Option Int)
  (defn show [opt]
    (match opt
      [None "None"
       (Some v) (str-concat "Some(" (str-concat (show v) ")"))])))
```

**Polymorphic implementations**: The target includes type variables, optionally with trait constraints. Polymorphic impl methods are constrained functions -- they are monomorphised at each call site.

```clojure
(impl Display (Option :Display a)
  (defn show [opt]
    (match opt
      [None "None"
       (Some v) (str-concat "Some(" (str-concat (show v) ")"))])))
```

**Higher-kinded trait implementations**: For HKT traits, slot 1 echoes the
declared constructor-variable binder, while slot 2 is a trait-constructor
pairing. The pairing head is independently a `trait_ref`: it may be bare or
module-qualified and MUST resolve to the same canonical trait identity as slot
1. The `con_target` remains a bare type constructor name without parameters or
qualification:

```clojure
(impl (Functor f) (Functor Option)
  (defn fmap [g opt]
    (match opt
      [None None
       (Some v) (Some (g v))])))

(impl (fmt/Functor f) (fmt/Functor Option)
  (defn fmap [g opt]
    (match opt
      [None None
       (Some v) (Some (g v))])))
```

Methods within an `impl` block MUST use the `defn` keyword (not `defn-`). They are always public. Each method's name MUST correspond to a method declared in the trait being implemented.

### 2.2.5 `defmacro` -- Macro Definition
<!-- coverage: [Tested tests/spec_09_macros::defmacro_identity_expands, tests/spec_09_macros::defmacro_multi_clause_dispatch, tests/spec_09_macros::batch_defmacro_begin_splicing] -->

```ebnf
defmacro_form = '(' defmacro_kw name docstring? macro_params expr ')'
              | '(' defmacro_kw name docstring? macro_clause+ ')'

defmacro_kw   = 'defmacro' | 'defmacro-'

macro_params  = '[' fixed_param* rest_clause? ']'

fixed_param   = SYMBOL

rest_clause   = '&' SYMBOL

macro_clause  = '(' macro_params expr ')'
```

The `defmacro` form defines a compile-time macro. The `defmacro-` variant makes it module-private.

The macro body receives its arguments as `Sexp` values and MUST return a value of type `Sexp`. A macro whose body has a different return type is a compile-time error.

**Fixed parameters**: Each fixed parameter binds to the corresponding argument's S-expression.

```clojure
(defmacro my-if [cond then else]
  `(if ~cond ~then ~else))
```

**Rest parameters**: The `&` marker (§1.4.8) before the last parameter captures all remaining arguments as an `(SList Sexp)`.

```clojure
(defmacro my-add [& args]
  `(+ ~@args))

(my-add 1 2 3)  ; expands to (+ 1 2 3)
```

**Zero-argument macros**: A macro with no parameters expands when referenced as a bare symbol (without parentheses).

```clojure
(defmacro always-one [] (SexpInt 1))
always-one  ; -> 1
```

An optional docstring MAY appear between the name and the parameter list:

```clojure
(defmacro my-and "Logical conjunction of two expressions" [a b]
  `(if ~a ~b false))
```

Macros are expanded iteratively to a fixed point before AST construction. The body MAY use quasiquote (`` ` ``), unquote (`~`), and unquote-splicing (`~@`) as described in [1. Lexical Structure](01-lexical.md), Section 1.6.

### 2.2.6 `mod` -- Module Declaration
<!-- coverage: [Tested tests/spec_08_modules::synthetic_primitives_module_available] -->

```ebnf
mod_form     = '(' 'mod' MODULE_NAME ')'
             | '(' 'mod-' MODULE_NAME ')'
```

The `mod` form declares a child module. `MODULE_NAME` MUST be a simple symbol (no dots, no qualifications). The child module's source is loaded from a file with the same name and a `.cl` extension, resolved relative to the current module's file. The `mod-` variant declares a private submodule accessible only within the declaring module's subtree.

```clojure
(mod math)        ; declares child module 'math', loaded from math.cl
(mod- internal)   ; declares private child module 'internal'
```

### 2.2.7 `import` -- Module Import
<!-- coverage: [Tested tests/spec_08_modules::import_specific_name_compiles_and_runs] -->

```ebnf
import_form  = '(' 'import' '[' import_spec+ ']' ')'

import_spec  = module_ref names_list

module_ref   = MODULE_PATH
             | '(' MODULE_PATH SYMBOL ')'           (* with alias *)

names_list   = '[' name+ ']'                         (* specific names *)
             | '[' '*' ']'                            (* glob import *)
             | '[' SYMBOL '.*' ']'                   (* member glob *)
             | '[' ']'                                (* alias-only *)

name         = SYMBOL                                (* bare — local = source *)
             | DOTTED_SYMBOL                         (* selective member *)
             | '(' SYMBOL SYMBOL ')'                 (* rename: (source local) *)
             | '(' DOTTED_SYMBOL SYMBOL ')'          (* rename of selective member *)
```

The `import` form brings names from other modules into the current scope. The body is a bracket containing pairs of module references and name lists.

**Module references**: A bare module path, or a parenthesized `(path alias)` pair that introduces a local alias.

**Name lists**:
- `[name1 name2]` -- import specific names
- `[*]` -- import all public names from the module
- `[Display.*]` -- import all members (methods/constructors) of a type or trait
- `[]` -- import nothing; used with aliases for qualified access
- `[(source local)]` -- import `source` as the local bare name `local` (rename)

```clojure
(import [core.option [Some None Option]
         core.string [concat]
         (core.io io) [*]
         core.option [(Some Maybe-Just)]
         math []])
```

See [§8.3](08-modules.md#83-import) for full import semantics including renames (§8.3.5) and accessibility-after-import (§8.3.11).

### 2.2.8 `export` -- Module Export
<!-- coverage: [Tested crates/cranelisp-frontend/src/module_extract/tests.rs::test_export_specific] -->

```ebnf
export_form  = '(' 'export' '[' export_spec+ ']' ')'

export_spec  = module_ref names_list                 (* same module_ref + names_list as import *)
```

The `export` form re-exports names from child or imported modules as part of the current module's public interface. The grammar is **symmetric with `import`**: any module-alias or symbol-rename form valid in an import is also valid in an export.

- `(export [(core.string str) [concat join]])` — re-exports `concat`, `join` AND mounts `core.string` at `current-module/str` (full transparent mount, public).
- `(export [m [(Some Just)]])` — re-exports `Some` from `m` under the local name `Just`.

```clojure
(export [core.option [Some None Option]
         core.string [*]
         (core.io io) [*]])
```

See [§8.4](08-modules.md#84-export) for full export semantics including module mounting (§8.4.4) and renamed re-exports (§8.4.5).

### 2.2.9 `platform` -- Platform Declaration
<!-- coverage: [Tested tests/spec_platforms::platform_print_via_test_capture] -->

```ebnf
platform_form = '(' 'platform' SYMBOL ')'
```

The `platform` form declares which platform DLL provides IO operations for the program. It is **only valid in the entry module**. Library modules and non-entry modules MUST NOT use `platform`; they access platform functions via `import`:

```clojure
;; Entry module only:
(platform stdio)

;; Any module that needs platform functions:
(import [platform.stdio [*]])
```

`platform` is processed during the module loading phase. It is NOT an AST node.

## 2.3 Expression Forms
<!-- coverage: [S122 — partial: §2.3.9 is partially evidenced and §2.3.10 carries no test annotation; the other children are annotated] -->

```ebnf
expr         = literal
             | var_ref
             | let_expr
             | if_expr
             | fn_expr
             | match_expr
             | annotate_expr
             | vec_lit
             | apply_expr
```

### 2.3.1 Literals
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_integer_literal] -->

```ebnf
literal      = INTEGER
             | FLOAT
             | BOOLEAN
             | STRING
```

Literals evaluate to their corresponding values. See [1. Lexical Structure](01-lexical.md) for the lexical rules.

```clojure
42            ; Int
3.14          ; Float
true          ; Bool
"hello"       ; String
```

### 2.3.2 Variable Reference
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_variable] -->

```ebnf
var_ref      = SYMBOL
```

A symbol in expression position is a variable reference. The symbol is resolved through the name resolution rules described in [8. Modules](08-modules.md). The symbol MAY be simple (`foo`), qualified (`math/sin`), or dotted (`Option.Some`).

```clojure
x             ; local variable
inc           ; function reference
Option.Some   ; constructor reference
math/sin      ; qualified reference
```

### 2.3.3 `let` -- Local Bindings
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_let] -->

```ebnf
let_expr     = '(' 'let' '[' binding+ ']' expr ')'

binding      = SYMBOL expr
```

The `let` form introduces local bindings. The binding list is a bracket containing pairs of names and value expressions. Bindings are evaluated left to right; each binding MAY reference earlier bindings in the same `let`. The body expression is evaluated in the scope of all bindings.

The binding list MUST contain an even number of elements (alternating names and values). The body MUST be exactly one expression.

```clojure
(let [x 1
      y (+ x 1)]
  (* x y))       ; -> 2
```

Binding values MAY include type annotations:

```clojure
(let [x :Int 42
      opt :(Option Int) None]
  x)
```

### 2.3.4 `if` -- Conditional
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_if] -->

```ebnf
if_expr      = '(' 'if' expr expr expr ')'
```

The `if` form evaluates a condition, then evaluates exactly one of the two branches. The condition MUST have type `Bool`. Both branches are required and MUST have the same type.

```clojure
(if (> x 0)
  "positive"
  "non-positive")
```

### 2.3.5 `fn` -- Lambda Expression
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_lambda] -->

```ebnf
fn_expr      = '(' 'fn' param_list expr ')'
```

The `fn` form creates an anonymous function (lambda). The parameter list uses the same syntax as `defn`. The body is a single expression. Lambdas capture variables from their enclosing scope (closures).

```clojure
(fn [x] (* x x))

(fn [:Int x :Int y] (+ x y))

(let [n 10]
  (fn [x] (+ x n)))      ; closure capturing n
```

### 2.3.6 Function Application
<!-- coverage: [Tested+Neg crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_apply, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_vec_parses_as_call, tests/spec_08_modules.rs::annotation_in_paren_is_application_of_annotated_element, tests/spec_04_expressions.rs::auto_curry_two_param_partial_apply, tests/spec_04_expressions.rs::auto_curry_too_many_args_error_neg] -->

```ebnf
apply_expr   = '(' expr expr* ')'
```

A parenthesized list whose head is not a special-form keyword is a function application. The first element (callee) MUST evaluate to a function. The remaining elements are arguments. Arguments are evaluated left to right.

If the callee is a keyword (`let`, `if`, `fn`, `match`, `trace`), the form is parsed as the corresponding special form instead.

```clojure
(inc 5)                       ; named function call
((fn [x] (* x x)) 7)         ; lambda call
(f 1 2 3)                     ; variable call
```

**Auto-currying**: If a function is called with fewer arguments than its parameter count, the result is a closure that captures the applied arguments and accepts the remaining ones. This applies to all functions.

```clojure
(defn add [x y] (+ x y))
(let [inc (add 1)]           ; auto-curry: (add 1) -> (fn [y] (+ 1 y))
  (inc 5))                    ; -> 6
```

### 2.3.7 `match` -- Pattern Matching
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_match] -->

```ebnf
match_expr   = '(' 'match' expr '[' match_arm+ ']' ')'

match_arm    = pattern expr
```

The `match` form inspects a scrutinee value against a sequence of patterns. Arms are tested in order; the body of the first matching arm is evaluated. See Section 2.5 for pattern syntax.

The arms bracket MUST contain an even number of elements (alternating patterns and bodies). All arm bodies MUST have the same type.

```clojure
(match opt
  [None "nothing"
   (Some v) (show v)])

(match color
  [Red "red"
   Green "green"
   Blue "blue"])
```

### 2.3.8 Type Annotation
<!-- coverage: [Tested+Neg crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_is_recursive_and_stacks, crates/cranelisp-frontend/src/reader/tests.rs::annotation_fold_rejects_dangling_delimiters_at_introducer, tests/annotation_fold_macro_arg_0708.rs::annotation_folds_in_macro_argument_position, tests/spec_08_modules.rs::annotation_binds_top_level_following_form, tests/spec_08_modules.rs::annotation_type_mismatch_is_unify_error, tests/spec_08_modules.rs::annotation_unknown_type_is_error, tests/spec_08_modules.rs::annotation_in_paren_is_application_of_annotated_element, tests/spec_08_modules.rs::annotation_in_paren_unify_precedes_not_a_function] -->

```ebnf
annotate_expr = annotation expr
```

The annotation `:` **binds the immediately-following form**, producing an `annotate_expr`. It is a **`^`-style reader macro** — in the manner of Clojure's `^` type-hint reader macro, it reads the next form and attaches a type-unifying annotation to it — and is **never a standalone atom or variable reference**. There is no expression whose meaning is a bare `:Type`; the introducer always consumes a following form. Because `:` reads the following form the way `^` does, **whitespace between `:` and that form is permitted**: `: Int` ≡ `:Int` and `: (Fn [Int] Int)` ≡ `:(Fn [Int] Int)` (user ruling 2026-07-20). The bound form **MUST be a type expression** (§2.4) — `:` is **not** a keyword constructor and **not** a typed-racket-style declaration form; a bound form that is not a type expression is a compile-time error. A **dangling qualifier** in the bound form — `:foo/`, `:a.b/` (§8.5.1) — is a **located error** at the offending token, never a silent degradation to `:foo` / `:a.b`. [S114]

**`annotate_expr` is built from the read-time annotated node. [S115]** Per the 2026-07-21 user ruling (§1.4.5), the pairing of `:` with the following form is performed by the **reader**, which emits one structural annotated node; `annotate_expr` is that node recognised as an expression. Position-independence is therefore **structural** — the node already exists in the read tree wherever a form was read — and the enumeration below is illustrative rather than the mechanism that grants each position. Because the fold precedes every later pass, it also reaches positions that are not expressions at the moment they are inspected: **macro-call arguments** (§9.1) and **quoted/quasiquoted data** (§1.4.5).

Because `annotate_expr` is itself a first-class `expr` (it appears in the `expr` production of §2.3), an annotation MAY appear in **every** expression position. This includes:

- a standalone / top-level form,
- a parenthesized expression,
- a function-application argument,
- a `let` / binding value,
- a `match` arm body,
- an `if` / `fn` / `let` body, and
- a vector element.

The inner form's inferred type MUST unify with the annotation. This unification is performed **during typechecking**, when the `annotate_expr` node is inferred — *before* any application or evaluation semantics of an enclosing form take effect. Consequently, when an enclosing form is otherwise ill-formed (e.g. applying a non-function), the annotation's unification check is reported first.

A leading `:Type` inside a parenthesized list **annotates the single following element** — it is NOT the application callee and NOT an annotation of the whole list. The reader binds `:Type` to the next form, yielding a **one-child list** whose sole child is the annotated node; the list is then the ordinary application of that one annotated element. `(:Type form)` is therefore **not a special form**. (The one-child list is the ground of this rule: the fold happens as the list's children are read, so the list never has two children to choose between. [S115])

Stacked annotations chain: `:A :B x` reads as `A` over (`B` over `x`) — the subject of the outer node is itself an annotated node (§3.9.3 stacked bounds). [S115]

See Section 2.4 for the `annotation` grammar.

```clojure
:Int 42                       ; annotate literal
:(Option Int) None            ; annotate polymorphic constructor
:(Fn [Int] Bool) even?        ; annotate function reference
```

The annotation is checked at compile time -- the expression's inferred type MUST be compatible with the annotation. This is useful for disambiguating polymorphic constructors and constraining return types.

**Normative examples.** The following table fixes the required behaviour:

| Source | Result | Why |
|---|---|---|
| `:Int 42` | `:primitives/Int 42` | annotation binds `42`; `Int` unifies with the inferred type |
| `:Float 42` | unify error (Int vs Float) | annotation binds `42`; the inferred `Int` fails to unify with `Float` |
| `:Foo 42` | unknown-type error | `Foo` names no type in scope |
| `(:Int 42)` | not-a-function (Int not callable) | the list is the application of the annotated element `(:Int 42)`; the annotation unifies (`Int` ✓) first, then the application fails because an `Int` value is not callable |
| `(:Float 42)` | unify error preceding the not-a-function error | the annotation's unify check (`Int` vs `Float`) is performed during typechecking before the application's not-a-function check |

### 2.3.9 Vec Literal
<!-- coverage: [S122 — partial: crates/cranelisp-frontend/src/ast_builder/tests.rs::test_vec_lit_integers and crates/cranelisp-frontend/src/ast_builder/tests.rs::test_vec_lit_empty evidence the bracket-only literal, crates/cranelisp-typecheck/src/infer/tests.rs::test_infer_vec_lit_type_mismatch the same-element-type rejection, tests/spec_04_expressions.rs::vec_literal_empty the pinned empty literal, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_vec_parses_as_call that `(vec ...)` is no core form, and tests/spec_11_stdlib.rs::macro_vec_elements the prelude macro route; `(vec ...)` rejected where no `vec` macro is available, a user binding named `vec` accepted, and the not-first-class rule are unevidenced] -->

```ebnf
vec_lit      = '[' expr* ']'
```

A bracket form in expression position is a Vec literal — a **variadic special form** recognised by the reader/typechecker, **not** a `Fn` and not an overloaded function. It accepts any number of element forms; it cannot be referenced as a value, partially applied, or used as an application callee. All elements MUST have the same type. An empty bracket `[]` is the zero-element case, typed `(Vec a)` with `a` unconstrained (its element type is inferred from context). An unpinned `[]` reaching code generation is the [§3.11](03-types.md#311-ambiguous-types) ambiguity case (a type error, fixed by `:(Vec Int) []`); see [§4.10](04-expressions.md#410-vec-literal).

`vec` is an ordinary library name, not core syntax and not reserved. A parenthesised `(vec ...)` form is an ordinary list form whose head is resolved by normal name resolution ([§8.6](08-modules.md#86-name-resolution)), including macro resolution ([§9.3](09-macros.md#93-macro-expansion)): where `vec` resolves to a `vec` macro — through the prelude, an import, or a qualified reference ([§9.3.6](09-macros.md#936-qualified-macro-references)) — the form is that macro's invocation; where it resolves to another binding, such as a user-defined function, the form applies that binding. The reference prelude's `vec` macro expands to a bracket literal ([§9.10.10](09-macros.md#91010-vec)). Neither the bracket literal nor the `vec` macro is a first-class function.

```clojure
[1 2 3]                       ; Vec of Int
["a" "b" "c"]                 ; Vec of String
[]                            ; empty Vec (type inferred)
```

### 2.3.10 `trace` -- Execution Trace
<!-- coverage: [S20] -->

```ebnf
trace_expr   = '(' 'trace' expr ')'
```

The `trace` form evaluates `expr` with function call instrumentation active and returns a `Trace` ADT value capturing the call tree. The body MUST be exactly one expression. The result type is always `Trace`, regardless of the type of `expr`.

`trace` is a **root special form** — a parser keyword like `let`, `if`, and `match`, recognised by the parser and typechecker before any name lookup. It is always available with no import and no module path (there is no `primitives/trace`), and its name is **reserved** (see [§2.9](#29-reserved-words)). The `Trace` and `TraceCall` types are defined in the `primitives` module and require explicit import for pattern matching (see [Section 3.2.4](03-types.md#324-trace-type)) — the deliberate form/ADT asymmetry described there.

```clojure
(trace (fact 5))              ; trace the execution of (fact 5)
(let [t (trace (f x))] t)    ; bind the trace value
```

See [Section 4.12](04-expressions.md#412-trace-expression) for the full evaluation semantics.

## 2.4 Type Expressions
<!-- coverage: [Tested tests/spec_03_types::annotation_expression_standalone; Tested+Neg tests/spec_03_types::bound_type_variable_in_a_type_annotation, tests/repl_introspection::constraint_inside_an_applied_type_is_displayed — the `bounded_var` production] -->

Type expressions appear in annotations, parameter lists, field definitions, and trait method signatures.

```ebnf
type_expr    = named_type
             | type_var
             | self_type
             | applied_type
             | fn_type
             | bounded_var

named_type   = TYPE_NAME                  (* starts with uppercase *)

type_var     = SYMBOL                     (* starts with lowercase *)

self_type    = 'self'

applied_type = '(' TYPE_NAME type_expr+ ')'

fn_type      = '(' 'Fn' '[' type_expr* ']' type_expr ')'

bounded_var  = ':' trait_ref (type_var | bounded_var)

trait_ref    = named_type
             | '(' named_type type_expr+ ')'
```

In `bounded_var`, each `trait_ref` MUST resolve to a trait, and the innermost
subject MUST be a type variable other than `self`; a concrete type is not an
admissible subject. Trait references MAY be module-qualified. This production
is available wherever a type expression is written, including inside `Fn`
types; admission and meaning of its bounds follow the surrounding position's
rules in [§3.9.4](03-types.md#394-bounds-inside-type-expressions). [Tested+Neg tests/spec_03_types::bound_type_variable_in_a_type_annotation, tests/repl_introspection::constraint_inside_an_applied_type_is_displayed]

**Symbol well-formedness.** A `SYMBOL` or `TYPE_NAME` appearing in a type expression MUST be a well-formed name. A **dangling-qualifier** spelling — a symbol run pairing `/` with an empty half: an empty local half (`Foo/`, `foo/`; a non-empty module path with no local name), or the symmetric empty module half (`/Foo`; a non-empty local name with no module path), §8.5.1 — is a **located compile-time error** at the offending token, exactly as in every other position. It is not a valid named type, type variable, or qualified type reference. A qualified type reference (`core.option/Option`, §8.5.3) MUST have a non-empty module path on the left of the `/` AND name a local symbol on its right. [S114]

### 2.4.1 Named Types

A symbol starting with an uppercase letter is a named type reference.

```clojure
Int                           ; 64-bit signed integer
Float                         ; 64-bit floating point
Bool                          ; boolean
String                        ; heap-allocated string
```

### 2.4.2 Type Variables

A symbol starting with a lowercase letter is a type variable, representing a polymorphic type parameter. The single exception is the reserved lowercase keyword `self` (see §2.4.3), which denotes the implementing type rather than a type variable.

```clojure
a                             ; type variable
b                             ; type variable
```

### 2.4.3 Self Type

The keyword `self` (lowercase) refers to the implementing type within trait method signatures. It appears in return type position and in type annotations on parameters. The spelling is the lowercase token `self`; there is no capitalized `Self` (a capitalized `Self` is parsed as an ordinary named type and fails resolution unless such a type exists).

```clojure
(deftrait Num
  (+ [a b] self))            ;; self = the implementing type (return type)

(deftrait Convertible
  (convert [:String s] self)) ;; s is String, returns self
```

`self` is NOT a type variable -- it is resolved at impl time to the concrete target type. Bare (unannotated) parameter names in trait methods also default to the implementing type, so `self` is primarily useful in return type position and in applied types like `(Option self)`.

### 2.4.4 Applied Types

A parenthesized type name followed by one or more type arguments creates a parameterized type application.

```clojure
(Option Int)                  ; Option applied to Int
(List String)                 ; List applied to String
(Result Int String)           ; Result with two type args
(IO Int)                      ; IO wrapping Int
```

### 2.4.5 Function Types

The `Fn` keyword followed by a bracketed parameter type list and a return type describes a function type.

```clojure
(Fn [Int] Bool)               ; Int -> Bool
(Fn [Int Int] Int)            ; (Int, Int) -> Int
(Fn [] String)                ; () -> String
(Fn [(Fn [a] b) (List a)] (List b))  ; higher-order
```

## 2.5 Pattern Syntax
<!-- coverage: [Tested] -->

Patterns appear in `match` arms. Each pattern is tested against the scrutinee value.

```ebnf
pattern      = constructor_pat
             | wildcard_pat
             | var_pat

constructor_pat = CONSTRUCTOR_NAME                    (* nullary — matched bare *)
                | '(' CONSTRUCTOR_NAME SYMBOL+ ')'    (* with bindings — at least one *)

wildcard_pat    = '_'

var_pat         = SYMBOL                              (* lowercase, not '_' *)
```

### 2.5.1 Constructor Pattern

A symbol starting with an uppercase letter is a constructor pattern. If bare, it matches a nullary constructor. If parenthesized, the trailing symbols bind the constructor's fields.

```clojure
None                          ; matches nullary None
(Some v)                      ; matches Some, binds field to v
(Cons h t)                    ; matches Cons, binds head to h, tail to t
Red                           ; matches nullary Red
```

The number of bindings MUST match the number of fields in the constructor.

**A parenthesized constructor pattern MUST bind at least one sub-pattern. [S115]** The `SYMBOL+` above is deliberate: parens on a constructor pattern are present *because* the constructor has fields to bind, so the content-free `(Red)` / `(None)` is **illegal** in pattern position exactly as `(deftype Flag (Flag))` is illegal in definition position (§5.2.2, *Parentheses on a constructor require content*). A **nullary** constructor is matched by its **bare** name — `Red`, `None` — never `(Red)`. This is the pattern-position instance of the one principle that governs `(Ctor)` everywhere: parens denote application/binding, and a nullary constructor is a value with nothing to apply or bind (§5.2.2, *A nullary constructor is a value, so no position spells it `(Ctor)`*). The same rule applies whether the head is bare or dotted: a dotted nullary is matched bare as `Maybe.None`, never `(Maybe.None)`. (User ruling 2026-07-21.)

### 2.5.2 Wildcard Pattern

The symbol `_` matches any value and binds nothing.

```clojure
(match opt
  [(Some x) x
   _        0])
```

Note: Patterns are **constructor / wildcard / variable only** — there are no literal patterns. An integer, float, string, or boolean literal MUST NOT appear in pattern position (§6.2, §6.6.2). To dispatch on a scalar value, use `if` with primitive comparisons in the arm body. A library may provide `case` sugar (§9.10.9). (FIXME 0433: a prior revision showed a literal-`0` pattern here, which the grammar forbids.)

### 2.5.3 Variable Pattern

A lowercase symbol (other than `_`) matches any value and binds it to the given name within the arm body.

```clojure
(match opt
  [None 0
   x (show x)])               ; x binds the entire Some value
```

### 2.5.4 Disambiguation

A symbol in pattern position is interpreted as follows:

- `_` -- wildcard pattern
- Starts with uppercase -- constructor pattern (nullary)
- Starts with lowercase (not `_`) -- variable binding pattern

There is no nested pattern matching -- constructor patterns bind field values to variables but do not recursively match on those fields.

## 2.6 Visibility
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_defn_private] -->

Definitions may be public or private, with access governed by [§8.7.3](08-modules.md#873-private-name-semantics). The visibility is indicated by a `-` suffix on the definition keyword:

| Public | Private | Description |
|---|---|---|
| `defn` | `defn-` | Function definition |
| `deftype` | `deftype-` | Type definition |
| `deftrait` | `deftrait-` | Trait declaration |
| `defmacro` | `defmacro-` | Macro definition |
| `mod` | `mod-` | Submodule declaration |

The following forms have no private variant:

| Form | Reason |
|---|---|
| `impl` | Trait implementations are always public |
| `import` | Imports affect only the current module's scope |
| `export` | Re-exports are inherently public |
| `platform` | Platform declarations are inherently public |

Library macros such as `const`/`const-` and `def`/`def-` follow `defmacro` visibility rules and are described in [Section 9.10](09-macros.md#910-example-prelude-macros).

By default (without the `-` suffix), all definitions are public. Import, qualified-reference and export access to private definitions follow [§8.7.3](08-modules.md#873-private-name-semantics).

## 2.7 Docstrings
<!-- coverage: [Tested crates/cranelisp-frontend/src/ast_builder/tests.rs::test_build_defn_with_docstring] -->

An optional docstring (a string literal) MAY appear between the name and the parameter list or body of a definition. Docstrings are preserved by the implementation and are available for introspection.

The following forms support docstrings:

| Form | Position |
|---|---|
| `defn` / `defn-` | Between name and param list / first variant |
| `deftype` / `deftype-` | Between type head and type body |
| `deftrait` / `deftrait-` | Between trait head and first method |
| `defmacro` / `defmacro-` | Between name and param list |
| Constructor definitions | Between constructor name and field list |
| Trait method signatures | Between method name and param list |

```clojure
(defn factorial "Compute n!" [:Int n]
  (if (= n 0)
    1
    (* n (factorial (- n 1)))))

(deftype (Option a) "A value that may or may not be present"
  (None "The absent case")
  (Some "The present case" [:a val]))

(deftrait Display "Convert values to strings"
  (show "Return the string representation" [x] String))

(defmacro my-unless "Evaluate body when condition is false" [cond body]
  `(if ~cond 0 ~body))
```

A docstring MUST be a string literal. It MUST NOT be a variable reference or expression -- only a literal `"..."` form in the correct position is recognized as a docstring.

## 2.8 Common Grammar Elements
<!-- coverage: [Tested] -->

This section collects grammar elements referenced by multiple rules above.

### 2.8.1 Names

```ebnf
name              = SYMBOL                (* function/macro/value name *)

TYPE_NAME         = SYMBOL                (* starts with uppercase *)

CONSTRUCTOR_NAME  = SYMBOL                (* starts with uppercase *)

TRAIT_NAME        = SYMBOL                (* starts with uppercase *)

MODULE_NAME       = SYMBOL                (* simple symbol, no dots *)

MODULE_PATH       = SYMBOL                (* may contain dots: core.option *)
```

Function, macro, and value names may start with lowercase or be operator symbols. Type names, constructor names, and trait names MUST start with an uppercase letter. Module names in `mod` declarations MUST be simple symbols; module paths in `import` and `export` MAY contain dots.

### 2.8.2 Parameter Lists

```ebnf
param_list   = '[' annotated_param* ']'

annotated_param = annotation SYMBOL       (* typed parameter *)
                | SYMBOL                   (* untyped parameter *)

annotation   = ':' TYPE_NAME              (* :Int, :Bool *)
             | ':' SYMBOL                  (* :a, :Num -- type var or trait *)
             | ':' '(' type_expr+ ')'     (* :(Option Int), :(Fn [Int] Bool) *)
```

Parameters are listed in square brackets. Each parameter is a symbol, optionally preceded by a type annotation.

**Concrete annotations** (`:Int`, `:String`, `:(Option Int)`) constrain the parameter to a specific type.

**Trait annotations** (`:Num`, `:Display`) add a trait constraint to the parameter's type variable, producing a constrained polymorphic function.

**Type variable annotations** (`:a`) constrain the parameter to match other parameters with the same type variable.

```clojure
[x y]                         ; untyped
[:Int x :Int y]               ; concrete types
[:Num x :Num y]               ; trait constraints
[:(Option Int) opt]           ; applied type annotation
[:(Fn [Int] Bool) pred]       ; function type annotation
```

### 2.8.3 Annotation Syntax

The annotation syntax is used in parameter lists, field definitions, let bindings, and standalone type annotations:

```ebnf
annotation   = COLON_PREFIX               (* :Int, :a, :Num *)
             | ':' type_expr_list          (* : (Option Int) *)
```

Where `COLON_PREFIX` is a colon-prefixed symbol from the lexical grammar (e.g., `:Int`, `:a`), and `type_expr_list` is a parenthesized type expression (e.g., `(Option Int)`, `(Fn [Int] Bool)`).

The colon serves as the annotation introducer — a `^`-style reader macro binding the following type form (§2.3.8), so **whitespace between the colon and that form is permitted** (`: Int` ≡ `:Int`). A colon followed (with or without intervening whitespace) by an uppercase-led name is a named type annotation; by a lowercase-led name, a type variable or trait constraint; by a parenthesized form, a compound type annotation. The bound form MUST be a type expression (§2.4). [S114] The introducer and its two halves are read as **one** form (`annotated_form`, §1.8) — the fold is a reader rule, so the `annotation` non-terminal above never stands alone in a read tree. [S115]

## 2.9 Reserved Words
<!-- coverage: [S131 — partial: that `vec` is outside the reserved set and bindable is held only by the exact set; otherwise Tested+Neg crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_defn_name, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_let_binder, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_fn_param, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_match_pattern_var, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_constructor_pattern_binding, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_defmacro_name, crates/cranelisp-frontend/src/ast_builder/tests.rs::test_reject_trace_defmacro_param and crates/cranelisp-frontend/src/ast_builder/tests.rs::test_constructor_name_unaffected for `trace` with its control; Tested+Neg tests/spec_02_grammar::reserved_words_neg_definition_and_binding_names, crates/cranelisp-frontend/src/ast_builder/tests.rs::every_reserved_word_refused_at_every_binder_position, crates/cranelisp-frontend/src/module_extract/tests.rs::reserved_word_refused_at_every_module_phase_binder, crates/cranelisp-frontend/src/ast_builder/tests.rs::reserved_set_is_exactly_spec_2_9, tests/s130_platform_refusals::pn1_reserved_platform_entry_import_and_nested_child_are_refused, tests/s130_platform_refusals::pn1_legal_prefixes_and_loaded_platform_remain_usable — every reserved word at every binder position, module names and aliases included; `platform` derived from a file] -->

The following names are **reserved words** — they are recognised directly by the parser and AST builder (and, for the special forms below, the typechecker) and have dedicated syntax. They are not ordinary identifiers, are always available with no import and no module path, and **cannot be shadowed**:

```ebnf
reserved_word = 'defn' | 'defn-' | 'deftype' | 'deftype-'
              | 'deftrait' | 'deftrait-' | 'impl'
              | 'defmacro' | 'defmacro-'
              | 'mod' | 'mod-' | 'import' | 'export' | 'platform'
              | 'let' | 'if' | 'fn' | 'match' | 'trace'
```

`trace` is a member of this list: it is a **root special form** (§2.3.10), recognised before any name lookup, always available with no import and no module path (there is no `primitives/trace`).

**Binding rejection.** A program MUST NOT define or bind the name `trace`. Any binder or definition position that names `trace` is **rejected** — it is not allowed-but-shadowed. In particular, each of the following is an error: [S76]

```clojure
(defn trace [x] x)         ; ERROR: trace is a reserved word
(let [trace 1] trace)      ; ERROR: trace may not be bound
(fn [trace] trace)         ; ERROR: trace may not be a parameter
```

This applies to every binder/definition position — `defn`/`defn-` names, `let`/`match` bindings, `fn`/`defn` parameters, and any other position that introduces the name `trace`. The reservation makes `(trace ...)` unambiguously the trace special form everywhere it appears.

**Module names.** Module-name and alias binders are subject to the reserved-word
rule above (§5 binder positions). In addition, the exact source-module name
`platform` is illegal even when derived from a file, including a top-level or
entry file, under [§8.1.2](08-modules.md#812-no-inline-module-declaration).
Names such as `platform_x` are not the reserved word `platform`. Q-0065 does
not extend this file-derived-name prohibition to other reserved words or
change their existing binder restrictions. [Tested+Neg tests/s130_platform_refusals::pn1_reserved_platform_entry_import_and_nested_child_are_refused, tests/s130_platform_refusals::pn1_legal_prefixes_and_loaded_platform_remain_usable, crates/cranelisp-frontend/src/module_extract/tests.rs::reserved_word_refused_at_every_module_phase_binder]
