---
id: Q-0069
title: One compiled copy of each generic instance, as the first work of S131?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Phase 6a working tree; reproduced by `qa` and binary `design` 2026-12-17
record: "[Binary design, stale instances (§23)](../../../design/int/s130-src-defects.md)"
blocks: S130's exit bar (cell XM1, grade A)
---

# One compiled copy of each generic instance, as the first work of S131?

## Situation

A generic function is compiled separately for each set of types it is used at.
Each result is an instance. Today every module that uses `m/f` at `Int` compiles
and keeps its own copy.

The user's direction, 2026-12-17, verbatim: "we don't want duplicated
monomorphisations sprinkled over modules. we already put trait implementations
in the deftrait module. why is this different?"

`arch` has withdrawn its earlier case for the copies. An `impl` has one writer,
fixed by the source, and that module holds its code. An instance can have many
users and no writer, so no module is its natural holder.

## Complication

The copies cause two known faults.

```clojure
; m.cl holds (defn f [x] 1); user has already called (f 4)
/mod m
(defn f [x] 2)
/mod user
(f 4)    ; 1, the old body
(f "s")  ; 2, a type not used before
```

```clojure
; a.cl and b.cl each call the same generic at Int
(import [a [*] b [*]])   ; refused: the two copies are seen as clashing names
```

One copy needs callers to reach an instance by its own name, where today they
use a position in a module's table. That touches four crates. Its size is not
known until it is designed.

## Alternatives

### A — one copy, designed and built from S131; a notice now

S131 opens with the design and a measured prototype. An instance belongs to no
module. S130 closes with the first fault carried by name, and prints a notice:

```text
Warning: user still runs the old m/f where it has already used it. Restart to bring it forward.
```

### B — keep the copies and update them all

S130 stays open to make a redefinition replace every copy (350 to 500 lines).
The copies remain. Most of this work is discarded if one copy is built later.

### C — one copy, in S130

S130 stays open for the design, the prototype and the build.

## Recommendation

A, recommended by `arch` and `sprint`. It meets the direction, and does not
build an update step that one copy makes unnecessary.

## Trade-offs

| | A | B | C |
|---|---|---|---|
| Redefinition across modules | Notice now, fixed by the redesign | Fixed in S130 | Fixed in S130 |
| Duplicate compiled code | Removed by the redesign | Stays | Removed in S130 |
| Compiler work now | 60 to 90 lines | 350 to 500 lines | Large, not sized |
| Risk | The known fault remains meanwhile | Changes a step every prompt entry uses | A four-crate change at the end of a sprint |

## Further detail

### Discussion so far

1. **User, 2026-12-17, verbatim:** "Q69: this is an interesting defect - it implies
   a serious issue with the implementation because there should only be one code
   pointer for a callable function at one location in the GOT for that module. How
   can two exist at once?"
   **Answer:** each compiled function does have one code pointer. A generic function
   has no compiled code of its own. Each module that used it held its own compiled
   copy, so two modules held two, and a redefinition reached only one.
2. **First conclusion, now withdrawn:** `arch` kept one copy per using module, so
   that a module's compiled output depends only on its own source and imports.
   `sprint` recommended carrying the fault with a notice.
3. **User, 2026-12-17, verbatim:** "The Q69 conclusion is probably wrong - we don't
   want duplicated monomorphisations sprinkled over modules. we already put trait
   implementations in the deftrait module. why is this different?"
4. **What was found:** the trait's module holds the record that an `impl` exists. The
   code of an `impl` for a concrete type is held once, by the module that wrote it.
   The code of a generic `impl` or function is copied into every module that uses
   it. So a module's table already holds what other modules wrote, and the first
   conclusion's main reason was wrong as stated.
5. **Why not the template's own module:** `list/map` used with `Option` needs two
   modules, and neither imports the other.
6. **Current conclusion:** one copy, held by no module, as A above.

### Records

- **Not affected by the choice:** the crash after an editor save (cell XM2) is
  repaired in S130, with corrections under way. The refused wildcard import has
  its own small repair, approved for S130: a compiled copy is never a public name.
- **Designs rejected by `arch`:** the first user holds the copy (depends on
  arrival order, so builds are not reproducible); a rule over the modules of the
  template and the types (no answer when neither imports the other).
- **Not yet known:** whether the object format and the cache's linker can carry a
  symbol for each instance on both platforms; whether an instance is truly
  independent of the module that asked for it; the total size. The prototype is
  to answer these before the design is settled.
- **Architecture:** `design/arch/symbol-table-lifecycle.md` §5.2.
- **Evidence:** cell XM1 (S130 evidence delta, section 13.41).

## Verdict

Ruled 2026-12-17, verbatim: "Q69: A, no notice needed."

One compiled copy of each instance, held by no module, opens S131. S130 carries
the fault by name, with its failing test, and prints no notice.
