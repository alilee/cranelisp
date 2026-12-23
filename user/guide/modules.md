# Modules — files, imports and public names

Split a program into files when you want separate namespaces or reusable code.
A file's path gives its module name; no namespace declaration goes inside it.
This guide uses the default prelude. Its arithmetic examples call primitives
explicitly so their dependencies are visible.

## A two-file program

These examples use the built-in function
[`primitives/pure`](../../spec/10-io.md#102-pure) to lift a result into `IO`.
The standard-library prelude re-exports it as `pure`.

Create these two files in an empty project directory. `mathx.cl` defines a peer
module; `app.cl` imports one of its public names:

<!-- sample: {"kind":"definition"} -->
```clojure
;; mathx.cl
(defn square [:Int x] (primitives/mul-i64 x x))
(defn- secret [] 99)
(deftype Shade Red Blue)
```

<!-- sample: {"kind":"definition","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n(defn- secret [] 99)\n(deftype Shade Red Blue)\n"}} -->
```clojure
;; app.cl
(import [mathx [square]])
(defn main [] (primitives/pure (square 7)))
```

Run `cranelisp --run app` from that directory. It prints nothing and exits `49`:
`primitives/pure` lifts the square into an IO action that yields it without
performing an effect. These are **two files**,
not one source block to paste into the REPL. All examples below use this project
unless another layout is given.

The project root is the base for module paths. `mathx.cl` names `mathx`, and
`a/b.cl` names `a.b`. A qualified symbol has a module before `/` and a name after
it: `mathx/square`. A type or trait member uses a dot after its parent name:
`mathx/Shade.Red`. See [spec §8.1](../../spec/08-modules.md#81-file-to-module-mapping).

A dotted CLI entry uses that same path mapping. In a separate empty directory,
create both the parent file and its declared child:

- `a.cl` contains `(mod b)`.
- `a/b.cl` contains `(defn main [] (primitives/pure 7))`.

`cranelisp --run a.b` resolves `a/b.cl`, produces no output and exits `7`:

<!-- sample: {"kind":"argv","args":["--run","a.b"],"exit":7,"files":{"a.cl":"(mod b)\n","a/b.cl":"(defn main [] (primitives/pure 7))\n"}} -->
```
```

Child names and import/export aliases introduce names, so avoid reserved words
such as `trace`; the compiler refuses them. See the
[reserved-word diagnostic](../errors/trait-impl-diagnostics.md#reserved-word-in-a-binder).

Each dotted step needs its parent's `mod` or `mod-` declaration; merely creating
`a/b.cl` is not enough.
Loading the child also compiles its parent, so an error in `a.cl` can prevent
`a.b` from running. See [parent declarations](../../spec/08-modules.md#811-naming-rules).
A filesystem target such
as `cranelisp --run a/b.cl` also works, but chooses its project root from the
path argument. Use the [CLI target reference](../cli-reference.md#choosing-what-to-compile-the-target)
when selecting the root for a larger project.

## Child declarations and peer imports

`mod` loads a child beneath the declaring file's stem. In a separate project,
create these two files:

<!-- sample: {"kind":"illustrative","reason":"Two-file layout, not one REPL module; the following transcript loads and executes this exact app fixture"} -->
```clojure
;; app.cl
(mod helpers)
(defn main [] (primitives/pure (app.helpers/answer)))

;; app/helpers.cl
(defn answer [] 7)
```

`cranelisp --run app` exits `7`. The child is `app.helpers`, and its canonical
qualified function name is `app.helpers/answer`. The declaration creates no
short alias: `helpers/answer` refers to a top-level `helpers` module. To shorten
the child path, explicitly declare `(import [(app.helpers h) []])` and use
`h/answer`. An alias can lead a dotted path too: `h.detail/f` reaches
`app.helpers.detail/f` when that child is declared.

You can also load that project from a REPL:

<!-- sample: {"kind":"repl","files":{"app.cl":"(mod helpers)\n(defn main [] (primitives/pure (app.helpers/answer)))\n","app/helpers.cl":"(defn answer [] 7)\n"}} -->
```
user> (import [app []])
user> (app/main)
Executing IO…
:primitives/Int 7
```

`(mod helpers)` does **not** load a sibling `helpers.cl`. A sibling is a peer:
use `(import [helpers [answer]])` to bring its public function into scope.
Declaring a child loads it; importing names determines which bare spellings you
can use. The precise file lookup is [spec §8.2.5](../../spec/08-modules.md#825-file-resolution).

A declared child is loaded beside the file that supplied its parent. If the
parent came from a library directory, a same-path project file or a file in an
earlier library directory does not replace that child. See
[declared-child lookup](../../spec/08-modules.md#825-file-resolution).

For example, create this separate project to keep a top-level `helpers` and
`app.helpers` distinct:

- `app.cl`: `(mod helpers)` and `(defn seed [] 7)`.
- `app/helpers.cl`: `(mod detail)` and `(defn answer [] (super/seed))`.
- `app/helpers/detail.cl`: `(defn answer [] 9)`.
- `helpers.cl`: `(defn answer [] 99)`.

An explicit alias can then reach the child's subtree:

<!-- sample: {"kind":"repl","files":{"app.cl":"(mod helpers)\n(defn seed [] 7)\n","app/helpers.cl":"(mod detail)\n(defn answer [] (super/seed))\n","app/helpers/detail.cl":"(defn answer [] 9)\n","helpers.cl":"(defn answer [] 99)\n"}} -->
```
user> (helpers/answer)
:primitives/Int 99
user> (app.helpers/answer)
:primitives/Int 7
user> (import [(app.helpers h) []])
user> (h.detail/answer)
:primitives/Int 9
```

Written module paths start at the top level unless they begin with an explicit
alias or `super`. A top-level `helpers.cl` can coexist with `app.helpers`;
`(mod helpers)` does not change what a path to the top-level module means.
This applies to imports, exports, qualified references and module-name REPL
commands. See [module paths](../../spec/08-modules.md#81121-module-path-ambiguity).

`(mod- internal)` declares a private child, accessible within the declaring
module's subtree. The inline form `(mod child ...forms...)` creates a child file
and rewrites the declaration to `(mod child)`; use it when you want the REPL to
extract a new module for you, rather than as a permanent in-file namespace.
See [spec §8.2](../../spec/08-modules.md#82-module-declaration).

At the prompt, typing the other form changes a child's privacy, with or without
a body. The REPL changes that word in the parent's file. Modules that may no
longer use the child fail at once, and the
[session locks](live-development.md#when-a-saved-file-does-not-compile) until you
mend them or change the child back. Here `geo.cl` holds `(mod jj)`, `geo/jj.cl`
defines `d`, and `other.cl` calls `(geo.jj/d)`:

<!-- sample: {"kind":"repl","files":{"geo.cl":"(mod jj)\n","geo/jj.cl":"(defn d [] 4)\n","other.cl":"(defn call [] (geo.jj/d))\n"}} -->
```
user> (import [other [call]])
user> /mod geo
geo> (mod- jj)
[updated: jj.cl]
[errors: other.cl]
  module error in {{ROOT}}/other.cl: at 15..23: module 'other' failed: type error: module `geo.jj` is a private submodule of `geo` (declared with `mod-`); not accessible from `other`
geo> (mod jj)
[updated: jj.cl]
[updated: other.cl]
[updated: user.cl]
geo> /mod
user> (call)
:primitives/Int 4
```

The REPL refuses the change while the parent's file does not parse; mend and save
that file first. See [REPL §14.2](../../repl/spec/14-file-watching.md#142-eager-recompilation).

A child can import its parent's definitions through `super`, including private
ones. It can also call `super/f` directly; `super.child/f` reaches a declared
child of the parent. It does not inherit the parent's imports: import
dependencies explicitly in each module that uses them. A parent that imports from its child while that
child imports `super` creates a dependency cycle and is refused. Test submodules
do not need a reverse import for discovery. See the [testing guide](testing.md),
[`super` imports](../../spec/08-modules.md#838-super-import), and
[dependency cycles](../../spec/08-modules.md#8102-circular-dependencies).

## Choose bare or qualified access

Open `cranelisp` in the original two-file project. These are REPL excerpts;
imports produce no result line, and the startup banner is omitted:

<!-- sample: {"kind":"repl","group":"mathx","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n(defn- secret [] 99)\n(deftype Shade Red Blue)\n"}} -->
```
user> (import [mathx [square]])
user> (square 7)
:primitives/Int 49
user> (mathx/square 8)
:primitives/Int 64
user> (import [(mathx mx) []])
user> (mx/square 9)
:primitives/Int 81
```

A selective import brings only its listed names into bare scope. A qualified
reference can load a module on demand without a bare import. An alias-only
import, as above, gives the module a shorter local name; it loads nothing until
used. `(import [mathx []])` imports nothing and registers no alias. One useful
null import is `(import [prelude []])`, which suppresses the implicit prelude.
See [spec §8.3](../../spec/08-modules.md#83-import).

To bring in every public name, use a glob. Continuing in the same session:

<!-- sample: {"kind":"repl","group":"mathx"} -->
```
user> (import [mathx [*]])
user> (square 5)
:primitives/Int 25
user> Shade.Red
:mathx/Shade mathx/Shade.Red ; deftype
```

A type import such as `[Shade]` gives access to `Shade.Red`; a member glob
`[Shade.*]` brings its constructors into bare scope. Importing members does not
bring the parent type into bare scope for annotations. The same distinction
applies to traits and their methods. See the [constructor guide](constructors.md),
[field-accessor guide](field-accessors.md), and
[accessibility table](../../spec/08-modules.md#8311-accessibility-after-import).

Renamed entries bind a local spelling, and selective member entries bind just
the requested constructor. In a fresh REPL in the same project:

<!-- sample: {"kind":"repl","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n(deftype Shade Red Blue)\n"}} -->
```
user> (import [mathx [(square sq) Shade.Blue]])
user> (sq 7)
:primitives/Int 49
user> Blue
:mathx/Shade mathx/Shade.Blue ; deftype
```

See [renamed imports](../../spec/08-modules.md#835-renamed-import) and
[member accessibility](../../spec/08-modules.md#8311-accessibility-after-import).

## Keep internals private; re-export a public facade

`defn` defines a public function; `defn-` defines a private one. A glob carries
only public names, and qualification does not bypass privacy. In the original
project, `(mathx/secret)` from an unrelated module reports that `secret` is
private to `mathx`. A child can reach its ancestors' own private definitions;
it still cannot use another module's imports as if they were definitions. The corresponding private definition forms
include `deftrait-` and `defmacro-`; see [spec §8.7](../../spec/08-modules.md#87-visibility).

`deftype-` hides construction and inspection. Public functions can return such
a value and accept it again, so callers can use an opaque handle without
knowing its fields. Its ordinary value display is retained. **Current compiler
limit:** callers outside the defining module cannot yet write the type's name
in an annotation, even fully qualified. Let inference carry it between public
functions; keep constructors, field readers and pattern matching inside the
module or its subtree. The specified name visibility is not yet delivered;
see [opaque types](../../spec/05-definitions.md#52-type-definition-deftype--deftype-).

Add `api.cl` to the original project, then open a fresh REPL there:

<!-- sample: {"kind":"definition","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n(defn- secret [] 99)\n(deftype Shade Red Blue)\n"}} -->
```clojure
;; api.cl
(export [mathx [square Shade]])
```

`(import [api [square]])` followed by `(square 7)` returns `49`. `export` makes
those names usable inside `api` and public to downstream importers. An ordinary
`import` keeps its local exposures private; importing something is not itself a
re-export. There is no need to import a name first and then export it.

You can explicitly re-export a private name that your module is allowed to
import, including a parent's private definition or a public definition reached
through a private child. The downstream reader uses the public facade; direct
access to the private origin remains restricted. A glob never selects private
names. Use `mod-` to restrict direct access to a subtree, and choose the facade's
explicit exports deliberately. See [visibility exceptions](../../spec/08-modules.md#873-private-name-semantics).

An export mount adds a public module route. Replace `api.cl` with this file:

<!-- sample: {"kind":"definition","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n"}} -->
```clojure
;; api.cl
(export [(mathx math) [square]])
```

In a fresh REPL, refer directly through the mount; the compiler loads its owner:

<!-- sample: {"kind":"repl","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n","api.cl":"(export [(mathx math) [square]])\n"}} -->
```
user> (api.math/square 8)
:primitives/Int 64
```

The mount exposes the target module's public surface through `api.math`;
the name list also re-exports `square` directly from `api`. Renamed re-exports
use the same `(original local)` entry shape as imports. See
[spec §8.4](../../spec/08-modules.md#84-export).

When one route uses another, put import aliases in dependency order and export
mounts in dependency order. Targets resolve through earlier import aliases
first, then earlier export mounts, even if imports and exports are interleaved
in the file. An import target cannot use an export mount. For example,
`(import [(mathx mx) []])` lets a later `(export [(mx math) []])` mount `mathx`
as `api.math`. See [route-target order](../../spec/08-modules.md#81121-module-path-ambiguity).

Even with the export written first, `api.cl` can contain
`(export [(mx math) []])` followed by `(import [(mathx mx) []])`:

<!-- sample: {"kind":"repl","files":{"mathx.cl":"(defn square [:Int x] (primitives/mul-i64 x x))\n","api.cl":"(export [(mx math) []])\n(import [(mathx mx) []])\n"}} -->
```
user> (api.math/square 8)
:primitives/Int 64
```

Chained mounts also load their owners on demand. See
[qualified-name loading](../../spec/08-modules.md#854-auto-loading).

Before any call is checked, the compiler refuses distinct value declarations
under one spelling when their inferred types can overlap. Different trait bounds
do not distinguish them, and one overlapping clause is enough for a
multi-signature declaration. The error names the spelling and both declarations.
Rename an import with `(original local)`, rename a declaration, or remove the
conflicting exposure; qualifying a later call cannot repair registration.

For declarations admitted together by the
[registration rules](../../spec/08-modules.md#864-module-scope-candidate-registration),
a call may select among shared bare spellings by context and type; if it remains
ambiguous, qualify the declaration you mean. Qualification does not make an
overlapping registration valid. See [candidate selection](../../spec/08-modules.md#865-use-site-selection-and-ambiguity) and the
[traits guide](traits.md#importing-trait-methods-a-method-reference-is-enough).

## Finding and editing modules

- The [CLI library-path reference](../cli-reference.md#where-cranelisp-looks-for-libraries-cranelisptoml)
  explains `CRANELISP_LIB`, `Cranelisp.toml` and the default `stdlib/` directory.
- `/imports` shows the current module's imports; `/exports mathx` shows a
  module's public surface. `/mod mathx` moves the REPL into that module.
- The [live-development guide](live-development.md) explains file watching,
  failed-save locks and persistence as you edit loaded modules.
- The [macros guide](macros.md) uses dependency modules for expansion helpers.
