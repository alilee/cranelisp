# Using a platform — bringing `print`, `read-line`, and friends into scope

To `print`, read a line or open a socket, you use a **platform** — a small native
library that supplies those effectful functions. The in-tree `stdio` platform
provides console operations. Compiler primitives such as `pure` and `sleep` need
no platform DLL; see [concurrency](concurrency.md) for those operations.

Using a platform is **two steps**, and missing the second is the usual first stumble:

<!-- sample: {"kind":"definition"} -->
```clojure
(platform stdio)                 ; step 1 — load the DLL and register its module
(import [platform.stdio [*]])    ; step 2 — bring its functions into scope

(defn main [] (print "hello world"))
```

If you only want to **use** a platform, this page is for you. To **write** a platform
of your own (in Rust), see [`writing-platforms.md`](writing-platforms.md) instead —
that is the author's side and none of it is needed to consume a platform.

## Step 1 — `(platform <name>)` loads and registers

<!-- sample: {"kind":"definition","group":"platform"} -->
```clojure
(platform stdio)
```

This resolves `stdio` to a DLL on the platform search path, loads it, and **registers
a synthetic module** named `platform.stdio` holding the functions the library exports
(`print`, `read-line`, …).

What it does **not** do: it does **not** bring those functions into your module's
scope. After `(platform stdio)` alone, writing `(print "hi")` fails with
`undefined variable: print` — the functions exist, in the `platform.stdio` module, but
nothing is imported yet. This is the common trap. `(platform <name>)` makes the module
*available*; it does not import from it, exactly like declaring a `mod` does not import
its names.

## Step 2 — `(import [platform.<name> [*]])` brings functions into scope

<!-- sample: {"kind":"definition","group":"platform"} -->
```clojure
(import [platform.stdio [*]])          ; everything the platform exports
;; or name what you use:
(import [platform.stdio [print read-line]])
```

Now `print` and `read-line` are bare names you can call. Import `[*]` for everything,
or list the specific functions — the same `import` form you use for any module.

## The module name is `platform.<name>` — **singular**

The synthetic module a platform registers is `platform.<name>` — **singular
`platform`**, with the platform's own name after the dot:

| Platform declared | Module to import from |
|---|---|
| `(platform stdio)` | `platform.stdio` |
| `(platform web)` | `platform.web` |
| `(platform my-io)` | `platform.my-io` |

A very easy typo is `platforms.stdio` (plural). There is **no** `platforms.stdio`
module, so `(import [platforms.stdio [*]])` fails with:

<!-- sample: {"kind":"illustrative","reason":"Output-only diagnostic fragment"} -->
```
module 'platforms.stdio' not found
```

If you see that error, it is almost always the plural `s` — change `platforms` to
`platform` (singular). The pattern `platform.<name>` is normative in
[`spec/08-modules.md §8.9.3`](../../spec/08-modules.md).

REPL and `--run` behave identically here: without the import, both report
`undefined variable: print`; add the import and both work.

## A minimal working example

Put this in `hello.cl` and run it with `--run`, with the platform on the search
path ([below](#finding-the-dll--the-platform-search-path)):

<!-- sample: {"kind":"definition"} -->
```clojure
(platform stdio)
(import [platform.stdio [*]])

(defn main [] (print "hello world"))
```

<!-- sample: {"kind":"illustrative","reason":"Shell launch and stdout"} -->
```
$ CRANELISP_PLATFORM_PATH=/path/to/cranelisp/target/debug cranelisp --run hello.cl
hello world
```

`main` must return an `IO` action; `print` does, so this is a well-formed IO program.
For the wider IO model (why effects have type `(IO a)`, how `main` is forced), see
[getting-started § Platforms and IO](../getting-started.md#platforms-and-io) and the
worked [`examples/29-hello-io.cl`](../../examples/29-hello-io.cl).

## Finding the DLL — the platform search path

`(platform stdio)` can only load the platform if the DLL is on the **platform search
path**: a `platforms/` directory under the project root or under a lib directory,
then any configured platform directories. The learning sequence's
`examples/lib/platforms/` holds checked-in Linux symlinks (`stdio.so`,
`test-capture.so`) to Cargo's `target/debug/` output, so `stdio` resolves there <!-- doc-check: literal reason="Example symbol or generated runtime path, not a source citation" -->
with no configuration on Linux. On macOS, in `exemplar/`, and in your own project,
add the directory holding the built library — during development this is
typically Cargo's output:

- set `CRANELISP_PLATFORM_PATH=/path/to/cranelisp/target/debug` in the
  environment, **or**
- add `platform-dirs = ["/path/to/cranelisp/target/debug"]` to your project's
  `Cranelisp.toml` (a relative entry resolves against the `Cranelisp.toml`
  directory).

Both are **additive** and follow the same union model as lib directories — see
[cli-reference § libraries](../cli-reference.md#where-cranelisp-looks-for-libraries-cranelisptoml)
and [`spec/08-modules.md §8.11.5`](../../spec/08-modules.md). If the DLL is not found
you get `platform 'stdio' not found` — that is a search-path problem (step-1 load),
distinct from the `undefined variable`/`module not found` scope problems above
(step 2).

## Platform compatibility

Use a platform built for the compiler's current ABI, **14**. A prebuilt `cdylib`
can come from a separate build for your host target; loading it in the REPL or
with `--run` needs no Rust toolchain. `--link` currently accepts only platforms
built in the compiler's own Cargo build, with its executable bundle. A separately
built `rlib` is insufficient even when its ABI stamp matches. See
[the author guide](writing-platforms.md) for that build constraint.

The loader checks the exported ABI stamp before passing host callbacks or reading
the manifest. At linked startup it checks the archive's stamp before entering the
platform and running `main`. Typical refusals are:

| Diagnostic | Recovery |
|---|---|
| `exports no ABI stamp` | Rebuild the platform against the current `cranelisp-platform` crate. ABI 12 and earlier do not export this stamp. |
| `ABI version … does not match expected 14` | The DLL and compiler differ. Rebuild the platform for the compiler you are running. |
| `ABI version … does not match the executable's 14 — rebuild the platform and relink` | The linked archive differs. Rebuild it with the compiler and relink; startup aborts before `main`. |
| Undefined `__cranelisp_abi_version_<name>` when linking | The archive lacks a stamp. Rebuild the platform and relink. |

A **layout-hash mismatch** is separate: the platform's embedded ADT schema no
longer matches the `.cl` types. Ask its author to
[regenerate the schema and rebuild](writing-platforms.md#regenerate-the-schema-after-changing-types).
`--run` and `--link` refuse this mismatch. The REPL warns and loads so an author
can regenerate the schema; this exception does not apply to an ABI mismatch.
A compiler/schema-format upgrade can also make the embedded schema unreadable.
If you see the hash warning, ask the platform author for a regenerated, rebuilt
artifact before invoking ADT effects: without an installed schema, an ADT
operation can abort even on a field-less value.

The precise checks are defined in the
[platform contract](../../design/arch/platform-interface.md#58-version-alignment-before-any-exchange)
and its [layout-hash section](../../design/arch/platform-interface.md#554-the-layout-hash-bind-the-artifact-to-the-live-tables).

## Checklist when `print` won't resolve

1. **`undefined variable: print`** → you declared `(platform stdio)` but did not
   `(import [platform.stdio [*]])`. Add step 2.
2. **`module 'platforms.stdio' not found`** → plural typo. It is `platform.stdio`
   (singular).
3. **`platform 'stdio' not found`** → the DLL is not on the search path. Set
   `CRANELISP_PLATFORM_PATH` or add `platform-dirs` (above).
