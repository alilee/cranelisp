---
id: Q-0009
title: Accept making a function stored with `def` callable directly, by having the standard library's `def` pass call arguments to the stored value?
status: open
owner: dev
sprint: 130
raised: 2026-12-13
checkpoint: cacc2f7a; REPL probes on 2026-12-13 with the debug build of that commit and the in-tree standard library
record: "[stdlib plan §6.1](../../../stdlib/plan-stdlib.md#61-function-valued-def-fixme-0800-face-3--user-decision); [FIXME 0800](../../../design/arch/fixmes/0800-def-macro-expansion-leaks-internal-thunk-name-and-blocks-call.md); [S130 evidence delta §4](../../../tests/plan/s130-evidence-delta.md#4-intake-stale-or-conforming)"
blocks: the standard library's `def` work, and its tests, which are written only once the behaviour is chosen
---

# Accept making a function stored with `def` callable directly, by having the standard library's `def` pass call arguments to the stored value?

## Situation

`def` gives a name to a computed value. It is not part of the core language.
The standard library defines it as a macro, a function that rewrites source
before it is compiled. `(def k (mk 10))` is rewritten into two definitions:

- a function `k-def` that takes no arguments and returns `(mk 10)`;
- a macro `k` that takes no arguments and rewrites a bare `k` into
  `(k-def)`.

So a bare `k` gives the stored value, whatever it is:

```clojure
(defn mk [n] (fn [a b] (+ n (+ a b))))   ; mk returns a two-argument function
(def k (mk 10))
k                     ;=> :(Fn [primitives/Int primitives/Int] primitives/Int) #closure
(let [g k] (g 1 2))   ;=> :primitives/Int 13
```

The specification describes this rewriting only as an illustration of what a
library can do; the language does not require a `def` at all. How `def`
behaves is therefore the standard library's choice, and the compiler is
correct either way.

You deferred this choice at the checkpoint on 27 November. No wording of
yours was recorded beyond the deferral.

## Complication

When the stored value is a function, calling it by name fails. The call
`(k 1 2)` is read as a use of the macro `k` with two arguments, and the macro
accepts none:

```clojure
(k 1 2)
;=> Error: macro error at 0..7: macro `user/k` returned malformed sexp at 0..7:
;   no matching clause for macro `user/k` with 2 argument(s); clauses accept 0 argument(s)
```

The message talks about macros, which the person who wrote `(def k …)` never
wrote. Worse, the compiler's own advice leads here. Supplying only some of a
function's arguments, as in `((mk 10) 1)`, is refused with "bind this
expression to a variable first". The natural way to bind it is `def`, and
then `(k 1)` gives the error above. The user guide currently says only that
this is undecided and offers no workaround.

## Alternatives

All three keep `def` a standard-library macro, and all three run the stored
expression exactly as often as today: once each time `k` is used.

### A — leave `def` as it is

A stored function is called only after giving it a local name.

```clojure
(def k (mk 10))
(let [f k] (f 1 2))   ;=> 13
(k 1 2)               ;=> the macro error above, unchanged
```

For someone writing Cranelisp, `def` is for values, and `defn` or a local
binding is for anything called. The user guide would say so and show the
`let` form. A clearer message, such as "`k` is a value; bind it with `let` to
call it", is not available: a macro has no way to report its own error, so
that message would need a compiler change, and the compiler is outside this
choice.

### B — `def` passes call arguments to the stored value

The macro `k` gains a second form: given arguments, it fetches the value
under a fresh, private local name and calls it with them. `(k 1 2)` becomes,
in effect, `(let [f (k-def)] (f 1 2))`.

```clojure
(def k (mk 10))
(k 1 2)              ;=> :primitives/Int 13
(k 1)                ;=> :(Fn [primitives/Int] primitives/Int) #closure   ; the rest awaits b
(let [f 100] (k f 2))  ;=> :primitives/Int 112   ; the caller's own f is untouched

(def n 5)
(n 1)
;=> Error: type error at 0..5: type mismatch: expected primitives/Int,
;   got (Fn [primitives/Int] t20)
;   in expansion of `(n 1)`
```

For someone writing Cranelisp, `def` behaves as it does in Clojure: a stored
function is called by its name, with all or some of its arguments. Calling a
stored value that is not a function gives a type error at the call.

### C — keep `def` for values and add a second word for callable bindings

`def` stays as in A. A new macro, named `defcallable` here as a placeholder,
does what B does.

```clojure
(defcallable k (mk 10))   ; `defcallable` is a placeholder name
(k 1 2)                   ;=> 13
(def j (mk 10))
(j 1 2)                   ;=> the macro error, as in A
```

For someone writing Cranelisp, they choose the word by whether they mean to
call the value. Using `def` for a function and then calling it still fails as
today.

## Recommendation

B, recommended by `dev` as the standard library's owner. It removes the dead
end the compiler's own advice leads into, matches Clojure, which this library
follows for naming and behaviour, and needs no new word; a probe with the
forwarding written by hand gave the answers shown under B.

## Trade-offs

| | A — leave as is | B — `def` forwards calls | C — a second word |
|---|---|---|---|
| For users | the dead end stays; the guide documents the `let` form | stored functions are called by name, fully or partly; a non-function gets a type error that names the call but speaks of the expansion | the dead end stays for `def`; a second word to learn and choose |
| Standard-library work | the user guide paragraph only | a second form in `def` and `def-`, with its own tests for calling, partial calling, no capture of the caller's names and the non-function error | the same as B, in a new macro, plus checking the new name against names the library reserves |
| Compiler work | none (a clearer message would need some) | none | none |
| Other owners | `docs` rewrites the guide paragraph | `docs` rewrites the guide paragraph; `spec` updates the illustration of `def`'s rewriting; `qa` allocates tests | as B, and the name needs your choice |
| Risk | none new | the REPL's description of `k` now lists two forms; the non-function message is less direct than "not a function" | as B, and two words that overlap |
| Fits this sprint | yes | yes; it is library-only and small | yes, once a name is chosen |

## Further detail

- **The record of the issue:** FIXME 0800, "a function-valued binding cannot
  be applied directly", deferred on 2026-11-27 at the Sprint 125 checkpoint
  between Phases 6a and 6b. Its other two concerns were closed then.
- **Conformance:** `qa` graded it conforming, not a defect, in the S130
  evidence delta §4: the specification's `def` (§5.7, a non-normative library
  illustration) is a no-argument macro.
- **The source:** `stdlib/defs.cl`, the `def` and `def-` macros at lines
  27–43.
- **The compiler's advice:** the message "auto-curry requires a named
  function; bind this expression to a variable first" is raised in
  `crates/cranelisp-typecheck/src/infer.rs` when only some arguments are
  supplied to an expression's result.
- **The probes (2026-12-13, REPL, `target/debug/cranelisp --no-cache`,
  standard library from `stdlib/`):** today's `(k 1 2)` and `(n 1)` give the
  macro errors shown. B was probed with the forwarding written by hand,
  `` (defmacro j ([] `(j-def)) ([& args] `(let [f# (j-def)] (f# ~@args)))) ``,
  where `f#` makes the fresh local name; the results are those shown under B.
  The plain forwarding `((k-def) 1)`, without the local name, is refused with
  the "bind this expression" message, which is why B binds first.
- **No custom macro errors:** the specification has no way for user code,
  including a macro, to raise an error of its own (§12.7: no `error`, `raise`
  or similar).
- **Obligations on any choice** (stdlib plan §6.1): stay a library macro;
  keep how often the stored expression runs; state the behaviour for closures,
  partial calls and non-functions; ship self-tests; and if the compiler fails
  the chosen behaviour, `test` writes a narrow failing reproduction.
- **Pages that describe `def` today:** `user/guide/live-development.md`
  ("The `def` macro's current boundary") and `spec/05-definitions.md` §5.7.
- **C's name:** must be checked against the library's managed names
  ([stdlib plan §1.5](../../../stdlib/plan-stdlib.md#15-managed-surface)) and the
  reserved collection verbs
  ([spec §11.4a](../../../spec/11-stdlib.md#114a-curated-collection-verb-naming-reservation-non-normative)).

## Verdict

Open.
