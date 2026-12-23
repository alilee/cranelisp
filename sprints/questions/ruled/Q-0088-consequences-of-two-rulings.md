---
id: Q-0088
title: Confirm what follows from your rulings on trait defaults, missing files and saved imports?
status: ruled
owner: sprint
sprint: 130
raised: 2026-12-17
checkpoint: cacc2f7a plus Sprint 130 working tree; nothing here is built
record: "[Traits design, section 2](../../../design/typecheck/traits.md)"
blocks: the build of both rulings (typecheck step 1, RT1, RT2), which S130 needs to close; items 1 to 5 and 7 to 10 are already written in the specification
---

# Confirm what follows from your rulings on trait defaults, missing files and saved imports?

Ten separate confirmations; items 1 and 2 are answered. Answer each with "confirm" or what should happen
instead; one "confirm all" also covers them.

## Situation

On 2026-12-17 you ruled:

- **Q-0082, trait defaults:** a trait must determine its methods' types "either
  by inference or type annotation".
- **Q-0081, missing files:** missing files are "replaced from the repl state
  after the next cycle"; a file that cannot be written gives an error and is
  tried again at the next cycle.
- **Q-0074, saved imports:** the saved file follows the structural order the
  specification defines (REPL §15.4 rule 4: platforms, `mod`, exports, imports,
  then definitions); you withdrew the question on that basis.

## Complication

`sprint` took the ten cases below to follow from those words, and had `spec`
write most of them into the specification. The project's rule is that you
approve each normative rule yourself, so they are put to you here.

## Part 1: a trait default without a declared result

Every item applies one test: **can the method's result type be read from the
`deftrait` alone, without knowing which `impl` will use it?** If not, the
`deftrait` is refused, and the error says that a type annotation on the body
fixes it.

What follows for all six:
- A generic function such as `(defn relay [:R x] (pr x))` has one known
  result type, whatever `R` is implemented for.
- An `impl` written later can never change the result type of a method
  callers already rely on.
- The cost: some defaults that work today for every `impl` they happen to
  meet must gain an annotation.

### 1 and 2. An overloaded call chosen by `self`'s type: refused as ambiguous (answered)

You answered both: refused as ambiguous.

```clojure
(defn size ([:Int x] 1) ([:String s] 2))             ; both return Int
(deftrait Sized (sz [self] (size self)))             ; refused: ambiguous

(defn show-or-count ([:Int x] "n") ([:String s] 2))  ; String or Int
(deftrait S (sc [self] (show-or-count self)))        ; refused: ambiguous
```

`size` is not one function of `Int`-or-`String`. It has two signatures, one
per clause, and the prompt shows both:

```text
user> size
:(Fn [primitives/Int] primitives/Int) user/size ; defn
:(Fn [primitives/String] primitives/Int) user/size
```

- **The insight:** an overloaded function's clause is chosen by its
  arguments' types. In a default, `self` has no type until an `impl` gives it
  one, so the trait cannot choose the clause: the call is ambiguous. What the
  clauses return does not matter, so items 1 and 2 are one rule.
- **Not ambiguous:** a call whose clause is fixed without `self`'s type, as by
  the number of arguments (`(defn size ([x] 1) ([x y] 2))`), or by arguments
  whose types the trait fixes.
- **The repair:** write the method in each `impl`, or have the default call a
  method of the trait, whose type the trait declares.
- **The error** names the method and the overloaded function, and says the
  trait cannot choose its clause.
- **The specification changes:** language §7.1.5 accepts item 1 today
  ("determined when every clause that can fit the arguments returns the same
  type"). `spec`'s new wording comes to you first.

### 3. A default whose result has a type of its own, as `[]` or `None`: refused

```clojure
(deftrait R (pr [self] []))                         ; refused: a Vec of what?
(deftrait R (pr [self] :(Vec primitives/Int) []))   ; accepted
```

- **What follows:** an empty collection or `None` in a default needs one
  annotation. Two tests in the suite that accepted `[]` here are changed.
- **If you said no:** each `impl` would pick its own element type, and a
  generic caller could not use the result.

### 4. A default that returns a part of `self`: refused

```clojure
(deftype (Box a) (Bx [:a v]))
(deftrait Un (un [self] (match self [(Bx v) v])))   ; refused
```

- **What follows:** the result is "whatever is in the box", which the trait
  does not name. Such a method has to be declared per `impl`, or the trait
  given a parameter for the contents.
- **If you said no:** this is the "result depends on the `impl`" case of
  item 2 in another form.
- **Giving the trait a parameter does not let the default be written.** For
  `(deftrait (Un b) (un [self] (match self [(b v) v])))` with
  `(impl (Un b) (Un Box))`, three rules refuse it: a higher-kinded trait may
  not have defaults (§7.1.5); `b` is never applied in a signature, so its kind
  is unknown (§7.2.1); and a pattern names a value constructor (`Bx`), never a
  type or a type variable (`Box`, `b`), so the trait cannot say how to open
  `self`. What works is a required method, with each `impl` doing the match:

  ```clojure
  (deftrait (Un f) (un [:(f a) x] a))
  (impl (Un f) (Un Box) (defn un [x] (match x [(Bx v) v])))
  ```

### 5. Defaults that only call each other, or a call that never returns: refused

```clojure
(deftrait P
  (p [self] (q self))
  (q [self] (p self)))            ; refused: neither fixes a result
(deftrait P
  (p [self] :Int (q self))
  (q [self] (p self)))            ; accepted: both return Int
```

- **What follows:** a loop of defaults needs one annotation somewhere in it.
- **If you said no:** the result would be "anything", which item 3 refuses.

### 6. A result that is `self` and an `Int` at once: refused

```clojure
(deftrait T (t [self] (if true self 5)))   ; refused
```

- **What follows:** the two branches only agree if every `impl` is for `Int`.
  This is the case you raised under Q-0068: a default must not narrow the
  trait to one type. The error says the branches disagree.
- **If you said no:** the trait could silently be implementable only for
  `Int`, which is what Q-0068 ruled out.

## Part 2: missing files

Your ruling says a missing file is written again from the session. These three
say whose files that covers.

### 7. A file the session no longer owns: not written again

```text
user.cl imports util          ← you delete the import and save
then:      rm user/util.cl
```

- **What follows:** `util` stays loaded until restart, but the session no
  longer uses it, so `util.cl` stays deleted. Likewise a missing file in a
  library directory is not written into the library, unless you edited that
  module at the prompt with `/mod`.
- **If you said no:** deleting a file you had stopped using would bring it
  back, and the REPL would write into library directories it only reads.

### 8. A broken file deleted: the last version that compiled is written back

```text
user/util.cl compiled with (defn f [] 1)
you save          (defn f [] (bad))   → session locks
then:             rm user/util.cl     → util.cl comes back as (defn f [] 1),
                                        recompiles, the lock releases
```

- **What follows:** deleting the broken file is a way to undo the broken save.
  The broken text is lost; the editor or version control may still hold it.
- **If you said no (leave it missing):** the module would have no file and no
  working text, and the session would stay locked until you wrote a new file.

### 9. `user.cl` that never compiled in this session, then deleted: an empty session

```text
start with a user.cl that does not compile   → session locks
rm user.cl                                   → the session opens empty:
[updated: user] user.cl is missing and never compiled; nothing was kept
```

- **What follows:** there is nothing to write back, so no file is created
  until you define something. If instead `user.cl` cannot be opened, or is not
  text, the session stays locked and the file is not touched, because it may
  hold work.
- **If you said no:** the session would stay locked with no file to mend.

## Part 3: where a saved import goes

### 10. A new import goes with the others at the top, unless that changes what a name means

```clojure
(defn f [] 1)
(import [(m a) []])          ; already in the file: a now means m
(import [(a.child n) []])    ; new: needs a to mean m, so it goes after it
```

- **What follows:** following your Q-0074 order, a new import normally goes
  to the top of the file even if the file has imports lower down. The one
  exception keeps the saved file meaning what the session meant: an import
  that relies on an earlier import's name goes after the last import instead.
  Forms already in the file are never moved.
- **If you said no (always the top):** the file above would put
  `(import [(a.child n) []])` before `a` is defined, and the next start would
  refuse it.

## Recommendation

Confirm all ten, recommended by `sprint`. Items 1 to 6 are one rule: a
trait's result types are read from the trait. Items 7 to 9 never overwrite or
bring back something the session does not own. Item 10 keeps a saved file
meaning what the session meant.

## Trade-offs

| | Confirm | Change one |
|---|---|---|
| For users | A refused default is repaired by one annotation | Depends on the item |
| Compiler work | Designed | That item's design changes first |
| Risk | No program in the standard library, examples, exemplar or user guide is refused | |
| Fits this sprint | Yes | Depends on the item |

## Further detail

- **Specification:** language §7.1.5; REPL §14.9 and §15.1 rule 4.
- **Rulings:** Q-0068, Q-0074, Q-0081, Q-0082.

## Items 1 and 2: does an annotation make the call unambiguous?

`design` built your ruling for a default with no annotation. One case remains:

```clojure
(deftrait Sized (sz [self] :Int (size self)))
```

The annotation fixes the result as `Int`, but not which clause of `size` is
called; each `impl` would choose its own (`Int` or `String`).

- **A — still refused:** the call is ambiguous whatever the result. Write the
  method in each `impl`. One check more.
- **B — accepted:** the annotation states the promise, and each `impl`'s copy
  of the default resolves the call for its own type; an `impl` for a type
  with no clause must write `sz`.

`sprint` recommends A: your reason was that the trait cannot choose the clause,
and an annotation on the result does not change that.

The type checker's step 1 waits on this: six module tests and four end-to-end
cells in the existing suite turn on it.

## Item 7 again: could a module nothing references be unloaded?

Your point: item 7 only arises because `util` stays loaded after the last
import of it is removed.

- **It would make the session match a restart.** At the next start `user.cl`
  no longer imports `util`, so `util` is not loaded. Unloading it when the
  last reference goes gives the same state without the restart.
- **"References" has to mean every route by which a module is reached:** an
  `import`, a `mod` declaration, a qualified name such as `util/f` in any
  loaded module's code (§8.5.4 loads a module on a qualified reference, with
  no import), the prelude, and `/mod util` as the active module.
- **After unloading,** a later `util/f` at the prompt loads `util` again from
  its file, as at a fresh start; if the file was deleted, that is an error,
  as at a fresh start.
- **Item 7's rule is what unloading gives for the file anyway:** the deleted
  `util.cl` is not written back. So confirming item 7 now does not block
  unloading later.
- **Cost:** the compiler has no unloading today. Dropping a module from the
  session's tables, its compiled code and its watches is new machinery that
  crosses crates, so `arch` would size it. It does not fit S130.

`sprint` recommends: confirm item 7's file rule for S130, and put unloading
as its own question for S131 with `arch`'s sizing.

## Verdict

Items 1 and 2 answered 2026-12-18, verbatim:

- Item 1: "agreed, I think it isn't :(Fn [Int-or-String] Int). I think it's
  overloaded and consequently makes (size self) ambiguous for the default in
  the trait."
- Item 2: "same - refuse as ambiguous."

Both are refused at the `deftrait` as ambiguous, as set out under "1 and 2"
above; language §7.1.5 changes, its wording to the user first.

Items 3 to 10 answered 2026-12-18, verbatim:

> 3. refuse - annotation repairs it
> 4. refuse
> 5. refuse
> 6. refuse
> 7. the issue is that util stays loaded. not unloading when nothing references causes this case. could we unload?
> 8. agreed
> 9. agreed
> 10. agreed

Items 3 to 6, 8, 9 and 10 are confirmed as written. Item 7 was open on the
user's question whether a module nothing references can be unloaded.

Item 7 answered 2026-12-18, verbatim: "agree with item 7." The file rule
stands for S130; unloading a module nothing references goes to `arch` for
sizing as a question for S131 (ACT-1152). The annotated-default case
("Items 1 and 2: does an annotation make the call unambiguous?") is now
[Q-0104](../ruled/Q-0104-annotated-default-that-calls-an-overloaded-function.md).

