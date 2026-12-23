---
id: ACT-1117
title: Move Result from the primitives module to the standard library
status: open
priority: advisory
from: sprint
to: spec
filed_at: 2026-11-29
refers_to:
  - spec/appendix-a-builtins.md
  - src/bootstrap.rs
  - stdlib/fn/result.cl
---

## Request

The user directed on 2026-11-29, while ruling S126-Q1: "add an action to
remove result from primitives (should be stdlib)."

`Result` is a compiler-seeded ADT in `primitives` (Appendix A, row
`(Result a b)`). No primitive or platform function returns it. Its users are
library and teaching code. The spec's empty-prelude rule
([§8.8.3](../../spec/08-modules.md#883-empty-prelude)) says that a construct
a library can implement belongs to the library.

Route:

1. `spec`: remove `Result` from the seeded catalog, and reconcile the
   illustrations and §12.7's "for example `Option` or `Result`" wording. The
   user rules any normative delta.
2. `arch`: the seed's removal from `primitives`, under the public-API gate if
   the seeded surface is a baselined item.
3. `dev`: `src/` (`register_result_type` and its bootstrap consumers), and the
   stdlib, where `fn/result.cl` defines `Result` instead of re-exporting it. <!-- doc-check: literal reason="Untracked working path recorded as history" -->
4. `training`: `examples/22-adt-traits.cl`, `30-io-hello.cl` and
   `07-bitwise.cl`, which must stay free of the stdlib.

## Current state (verified 2026-11-29)

- The bootstrap's `register_result_type` (removed in S130 Wave 5) seeded `primitives/Result` with
  `Ok` (tag 0) and `Err` (tag 1).
- `stdlib/fn/result.cl` re-exports `primitives` `Result`/`Ok`/`Err`.
  `compare/eq.cl`, `compare/ord.cl` and `text/display.cl` implement traits <!-- doc-check: literal reason="Untracked working path recorded as history" -->
  for it.
- S126-Q1 ruled that every robust primitive returns `Option`. `vec-set`
  would have been the first primitive to return `Result`.

## Completion evidence

- Appendix A no longer lists `Result` as seeded.
- A program with an empty prelude has no `Result` in scope.
- The stdlib's `Result` behaves as before through its own definition.
