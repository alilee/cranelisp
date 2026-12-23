---
id: Q-0093
title: Does an implementation count only where its module is imported?
status: open
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; rewritten 2026-12-22; every result below run by `sprint` that day on the newest saved build
record: "[Binary design, section 37](../../../design/int/s130-src-defects.md)"
blocks: the repair of cell IB1, grade B
---

# Does an implementation count only where its module is imported?

## Situation

### What the feature is for

An implementation may be written in a third module, which holds neither the
trait nor the type. That is how you make one library's type work with another
library's trait. The language allows it on purpose: "**No orphan rules.** An
impl need not be declared in the trait's or type's module" (§7.12.1).

```clojure
;; t.cl
(deftrait T (tt [self] primitives/Int))
;; p.cl — the third module
(import [t [T]])
(impl T primitives/Int (defn tt [x] 6))
(defn z [] 1)
;; q.cl — uses it, and does not import p
(import [t [T tt]])
(defn k [] (tt 3))
```

An implementation has no name, so `q` cannot ask for it. The question is
whether `q` gets it anyway.

### What the specification says

Three places say no, `q` must import `p`, directly or through other modules:

- §8.6.7: "MUST consider only impls reachable through the **transitive import
  closure of the current module**. Impls in modules that the current module does
  not transitively import — even modules that happen to be loaded … — MUST NOT
  participate."
- §7.11.1: "bounded by the import graph, not the universe of compiled modules."
- §5.11.1: "The import-closure requirement above still applies."

Two sentences say yes:

- §7.11.2(a): "Dispatch never depends on an impl being *separately* visible at
  the call site."
- §5.11.1: "An impl becomes invisible from N only when at least one of `Trait`
  or `Type` is unreachable from N."

The first of these records your July ruling that importing a method is enough
to call it, without importing its trait. The ruling was about reaching the
*trait*. The sentence goes further than that.

## Complication

The compiler applies neither rule. It uses whatever is loaded at that moment:

| Program | Result |
|---|---|
| The entry imports `q` only | Refused: "no impl of trait t/T for type Int" |
| The entry imports `p`, then `q` | Accepted, `(k)` gives 6 |
| The entry imports `q`, then `p` | Refused |
| Prompt: `(p/z)`, then `(defn u [] (tt 4))` | Accepted and saved; **the next start is locked** |

So whether `q` is a valid module depends on what its users import, and in
which order.

## Alternatives

### A — it counts where its module is imported

`q` adds one import, and is then valid whoever uses it:

```clojure
;; q.cl
(import [t [T tt]])
(import [p [z]])        ; or (import [p [*]]) when p has nothing to name
```

Without the import, `q` is refused in every order, and so is `u` at the prompt.
An implementation in the trait's or the type's own module always counts.

### B — every loaded implementation counts

`q` stays as it is. The order of imports would no longer matter, because the
compiler would wait for the whole program before it judged `q`.

- `q` alone would still be refused, and `q` in a program with `p` accepted. A
  library could pass its own tests and fail in your program, or the reverse.
- At the prompt there is no whole program to wait for. `u` above is accepted
  because `p` happens to be loaded, and the next start has no reason to load it.

## Recommendation

A, recommended by `sprint`. It is what the specification's rule says, and the
only answer that lets you judge a module by reading it and its imports.

**Against A:** `q` must import a module whose names it never uses, and the error
cannot say which one, because the compiler may not have loaded it. The answer
is that B moves the same surprise to whoever uses `q`, who can do less about it.

## Trade-offs

| | A | B |
|---|---|---|
| For users | One import, in the module that needs it | No import, but a module's validity depends on its users |
| Specification | Two sentences corrected | The rule in three places reversed |
| Compiler work | Designed: 60 lines in the main program, 60 to 100 in the type checker | Not designed; no answer known for the prompt |
| Risk | Moderate: programs that relied on luck are refused | High |

A search found no program in the standard library, the examples or the exemplar
that A would refuse.

## Further detail

- **Your July ruling stays.** Importing a method without its trait is still
  enough to call it. Only the sentence's wider claim goes. The exact text comes
  to you before it is written.
- **Withdrawn from this question.** It used to ask you to accept two working
  programs being refused under A. One is `(h/f 3)`, where `h` imports `p` and
  `f`'s body needs the implementation. `f`'s code is in `h`, and `h` imports
  `p`, so §8.6.7 accepts it. The refusals came from a shortcut in the design,
  which judged `f`'s body only by the caller's imports. The design will be
  corrected to judge code by the imports of the module it is written in, and
  what a caller's type adds by the caller's as well.
- **Also withdrawn:** allowing implementations only beside their trait or type.
  §7.12.1 rules it out, and it would remove the feature's purpose.
- **What counts as an import:** an `import` or `export` that brings in at least
  one name or `[*]`, and the prelude. A path such as `(p/z)` "is NOT an implicit
  import" (§8.5.4). `(import [p []])` loads nothing (§8.3.7).
- **Other languages:** Haskell uses A's rule. Rust forbids third-module
  implementations. Clojure protocols behave as B does at the prompt.
- **Evidence:** S130 evidence delta, sections 13.103, 13.104 and 13.111.

## Verdict

Open.
