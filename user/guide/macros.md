# Macros — transform source before it runs

A macro receives source forms and returns a source form for the compiler to
expand and typecheck. Use a function for ordinary computation; use a macro when
you need to control the shape of the code, such as introducing a binding.
The [module guide](modules.md) introduces the dependency files used below.

The runnable groups on this page use a fresh REPL with the default prelude.
Each definition block precedes its uses. Result comments show expression values;
normal definition feedback is omitted. REPL transcripts are excerpts with the
startup banner and timing prefix omitted.

## Return a source form

`defmacro` takes a name, parameters and a body that returns `macros/Sexp`.
Quote (`'`) turns source into data, so `'7` is the source form for the integer
literal, rather than the integer result of evaluating it:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro always-seven [] '7)
(always-seven)                              ; => 7
```

The call expands to `7`, then the compiler checks and evaluates that expansion.
An ordinary macro parameter receives a `Sexp`, not the value of its argument.
`macros/Sexp` represents literals, symbols, lists, brackets and annotations;
`macros/SList` represents sequences of these forms. It is separate from the
standard library's ordinary `List`.
See [spec §9.1–§9.2](../../spec/09-macros.md#91-sexp-data-model).

Constructors can also build source explicitly, for example
`(macros/SexpInt 7)`. Use qualified constructor names, or import them with
`(import [macros [*]])`. Quote and quasiquote generate qualified constructor
references for you, so simple templates do not need that import.

## Quasiquote fills a template

A backtick quotes a template; `~` unquotes a computed form into it. Continuing in
the same session:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro twice [x] `(primitives/add-i64 ~x ~x))
(twice 21)                                  ; => 42
```

Both occurrences of `~x` insert the argument's source. If that source computes
something, the expanded code contains it twice. A macro does not automatically
arrange one evaluation.

`~@` splices a sequence of forms into a surrounding list or bracket. A rest
parameter receives the remaining arguments as an `(SList Sexp)`:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro call [f & args] `(~f ~@args))
(call primitives/add-i64 3 4)                ; => 7
```

Here `f` receives the symbol `primitives/add-i64`, and `args` holds the source
forms `3` and `4`. Splicing inserts two arguments into the call. `&args` and
`& args` are equivalent spellings. The name after `&` is a symbol only: a
rest pattern such as `[& [a b]]` is rejected with `expected name after '&'`.
Bracket destructuring belongs in ordinary parameter positions, not in that
rest binder. See
[quasiquote](../../spec/09-macros.md#94-quasiquote) and
[macro parameters](../../spec/09-macros.md#922-parameters).

## Match bracket parameters

A bracket parameter destructures the source bracket passed by the caller. This
example introduces a binding around the supplied body:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro with-value [[name value] body]
  `(let [~name ~value] ~body))
(with-value [n 8] (primitives/add-i64 n 1))   ; => 9
```

The bracket needs two elements for this clause. `(with-value [n] n)` produces a
compile-time macro error saying no clause matches; the REPL remains usable.
This source shape is rejected at compile time.

A macro can provide several clauses, selected in definition order by argument
count and bracket shape. A bracket pattern can itself end in `& rest` to collect
its remaining elements. See [spec §9.2.6–§9.2.7](../../spec/09-macros.md#926-multi-clause-macros)
for the matching rules.

## Locate a macro return-type error

Every clause body returns a `Sexp`. If one returns an ordinary value, the
compiler points at that clause's body, rather than the entire declaration.
For example, `(defmacro wrong ([x] 1) ([x y] 2))` reports a type mismatch
at the first body `1`: `expected primitives/Int, got macros/Sexp` on the
current binary. Replace the ordinary integer with quoted source, such as `'1`.
The location contract is [spec §9.2.1](../../spec/09-macros.md#921-syntax).

## Introduce temporary names carefully

When a template needs a private temporary binding, use an auto-gensym name
ending in `#`. Every `value#` in one written template stands for the same
generated name:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro once [x]
  `(let [value# ~x] (primitives/add-i64 value# value#)))
(let [value 100] (once 4))                    ; => 8
```

The generated binding does not capture the caller's `value`. A call nested in
another's argument, as in `(once (once 4))`, gets its own name, so the two do
not clash. A `value#` in a second template of the same macro is a
different name. To use one name in several templates, bind it with `let` and
insert it with `~`, as `twice-of` does below.

Write `x#` only in a template directly in the body of a `defmacro`. It is an
error in a template in a `defn`, in a `fn` that the macro's body runs, or
entered on its own. A `fn` that is part of the template's text is allowed, as
in `` `(fn [x#] x#) ``. A helper function that needs a generated name takes it
as an argument from the macro. Here `bind-to` is in its own file, `binders.cl`,
because the macro calls it [during expansion](#put-expansion-helpers-in-dependencies):

<!-- sample: {"kind":"definition"} -->
```clojure
;; binders.cl
(defn bind-to [name value body] `(let [~name ~value] ~body))
```

<!-- sample: {"kind":"repl","files":{"binders.cl":"(defn bind-to [name value body] `(let [~name ~value] ~body))\n"}} -->
```
user> (defn own-name [value] `(let [v# ~value] v#))
Error: parse error at 30..32: generated name `v#` is allowed only in a template directly in the body of a `defmacro`, not in a `fn` there or in any other form — a function that needs the name takes it as an argument from the macro
user> (import [binders [bind-to]])
user> (defmacro twice-of [x] (let [n `v#] (bind-to n x `(primitives/add-i64 ~n ~n))))
:(Fn [macros/Sexp] macros/Sexp) user/twice-of ; defmacro
user> (twice-of 4)
:primitives/Int 8
```

One `x#` gives one name in a call, however often the macro inserts it. To give
each item of a list its own name, let the macro call itself once for each item.
This macro evaluates its arguments in order, then calls `f` with the results:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro in-order
  ([f [& names]] `(~f ~@names))
  ([f [& names] arg & args]
    `(let [g# ~arg] (in-order ~f [~@names g#] ~@args))))
(in-order primitives/sub-i64 [] 9 2)          ; => 7
```

`/expand` shows generated names in the expanded code. Do not rely on their
spelling. A symbol that a macro builds from a string keeps its text, even if
that text looks like a generated name.

Identical top-level calls in one module give the same names. This matters when a
macro generates a definition, as in ``(defmacro mk [] `(defn made# [] 1))``. A
second `(mk)` replaces the first definition at the prompt, and is refused in a
file as an `illegal redefinition`. To get two definitions, give the macro a
parameter and call it with different arguments. See
[spec §9.8.1](../../spec/09-macros.md#981-auto-gensym).

Free references written in a template bind in the macro's defining module,
including its imports, aliases and `super`. A caller's same-spelled local or
definition does not redirect them; a missing name does not fall back to the caller. Caller-supplied forms
inserted with `~` or `~@` keep the caller's context.

Names deliberately introduced as bindings or declarations belong to the caller's
context. Such a binding can capture names in a caller-supplied body, as `with-value`
intentionally does. Use auto-gensym for private temporaries. See
[spec §9.8](../../spec/09-macros.md#98-hygiene).

For example, create `h.cl` with `(defn seven [] 7)`. In `forms.cl`, write
`(import [h [seven]])` followed by ``(defmacro mk [] `(seven))``.
A caller's own `seven` does not replace it:

<!-- sample: {"kind":"repl","files":{"h.cl":"(defn seven [] 7)\n","forms.cl":"(import [h [seven]])\n(defmacro mk [] `(seven))\n"}} -->
```
user> (import [forms [mk]])
user> (defn seven [] 3)
:(Fn [] primitives/Int) user/seven ; defn
user> /expand (mk)
(h/seven)
user> (mk)
:primitives/Int 7
```

## Put expansion helpers in dependencies

Define a macro before using it in the same module. This also applies within one
REPL `begin` input. A successfully installed macro is available to later forms;
a failed definition does not install a new macro.

A non-macro helper called **during expansion** belongs in a dependency module.
Putting a `defn` above the macro in the same file does not make that helper
available at expansion time. Create this separate three-file project:

<!-- sample: {"kind":"definition"} -->
```clojure
;; syntax-tools.cl
(defn quoted-seven [] '7)
```

<!-- sample: {"kind":"definition","files":{"syntax-tools.cl":"(defn quoted-seven [] '7)\n","forms.cl":"(import [syntax-tools [quoted-seven]])\n(defmacro seven [] (quoted-seven))\n"}} -->
```clojure
;; forms.cl
(import [syntax-tools [quoted-seven]])
(defmacro seven [] (quoted-seven))
```

<!-- sample: {"kind":"definition","files":{"syntax-tools.cl":"(defn quoted-seven [] '7)\n","forms.cl":"(import [syntax-tools [quoted-seven]])\n(defmacro seven [] (quoted-seven))\n"}} -->
```clojure
;; app.cl
(import [forms [seven]])
(defn main [] (primitives/pure (seven)))
```

Run `cranelisp --run app` from that directory: it prints nothing and exits `7`.
The built-in [`primitives/pure`](../../spec/10-io.md#102-pure) function lifts
the macro's result into `IO`.
The files are separate modules: `forms` depends on `syntax-tools`, and `app`
depends on `forms`. Qualified macro calls such as `(forms/seven)` also reach
dependency modules. See [availability and order](../../spec/09-macros.md#934-macro-availability-and-definition-order)
and [bootstrapping](../../spec/09-macros.md#912-bootstrapping-order).

## Keep generated nesting finite

The compiler accepts at most **512 levels of form nesting**, counting the whole
top-level form. The same limit covers written source and expanded code, including
a macro result that the reader never saw. An over-deep form is refused with a
located compilation-nesting diagnostic. Split deeply generated expressions into
smaller definitions rather than nesting them indefinitely.

This is separate from the **100 macro expansion depth** limit (expansion
that keeps invoking macros) and the **64 trait instantiation levels** limit
(ever-growing types). It does not limit how many elements a flat vector contains or ordinary
runtime recursion. See [compilation nesting](../../spec/appendix-c-nfr.md#c7-compilation-nesting-limit),
[macro divergence](../../spec/09-macros.md#933-re-expansion-and-fixed-point), and
[trait instantiation](traits.md#implementing-a-family-of-types).

## Preserve reader annotations

The reader folds `:Type form` into **one** annotated source value before the
macro receives it. A macro that transports its argument unchanged preserves
that wrapper automatically. Back in the original REPL group:

<!-- sample: {"kind":"definition","group":"macros"} -->
```clojure
(defmacro hold [form] form)
(hold :Int 42)                              ; => 42
```

`hold` receives one argument, not separate `:Int` and `42` arguments. Structural
matching needs to account for `macros/SexpAnnotated`, whose first payload is
the annotation without its colon and whose second payload is the subject.
Both payloads are source forms.

The focused [reader-annotation reference](syntax-command.md#macro-authoring-reader-annotations)
shows `core.syntax/annotated?`, `annotation` and `unannotate`, plus raw matching.
Use those helpers when you want to inspect or remove an annotation; keep the
wrapper when you only intend to forward the form. See
[spec §9.2.2](../../spec/09-macros.md#922-parameters).

## Inspect expansion and edit future uses

In the original REPL group, `/expand` (short form `/e`) shows expanded source
without evaluating it:

<!-- sample: {"kind":"repl","group":"macros"} -->
```
user> /expand (twice 21)
(primitives/add-i64 21 21)
user> (defmacro amount [] '7)
:(Fn [] macros/Sexp) user/amount ; defmacro
user> (defn saved [] (amount))
:(Fn [] primitives/Int) user/saved ; defn
user> (defmacro amount [] '9)
:(Fn [] macros/Sexp) user/amount ; defmacro
user> (saved)
:primitives/Int 7
user> (amount)
:primitives/Int 9
```

`/expand` shows a template reference's fully qualified name when it resolves to
one definition in the defining context. If argument types must still select
among candidates, or the defining module is not loaded, it keeps the spelling
and adds `; read in module <module>` before that symbol. Saved source keeps
what you wrote. See [expansion display](../../repl/spec/11-macro-introspection.md#111-expand-command).

Macro replacement affects **future expansions**. `saved` keeps the old expansion
until you redefine or reload it. `/sig`, `/doc`, `/info` and `/list` inspect
installed macros. See [live development](live-development.md#other-definitions)
and [REPL §18.4](../../repl/spec/18-redefinition.md#184-macro-redefinition).

Macro execution uses the same typed operation failures as other code. Resource
exhaustion or a compiler/runtime defect during expansion can still end the
compiler process, including the REPL. Validate a caller's source shape through
clauses and ordinary compile-time diagnostics where possible. See [spec §12.7](../../spec/12-runtime.md#127-error-model).

The [traits guide](traits.md#standard-library-implementations) shows `derive`
for generating implementations from a type declaration.

The standard prelude supplies macros such as `def`, `cond` and threading forms.
`def` still has an [unresolved application boundary](live-development.md#the-def-macros-current-boundary);
do not infer that it behaves like a core value-binding special form. For a
quick syntax reminder, use [`/syntax`](syntax-command.md); for precise macro
contracts, use [spec §9](../../spec/09-macros.md).
