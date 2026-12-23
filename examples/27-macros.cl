;; 27-macros.cl -- Compile-time code transformation with macros
;;
;; Macros transform code at compile time. A macro receives its arguments
;; as syntax trees (Sexp values) and returns a new syntax tree that
;; replaces the macro call.
;;
;;   (defmacro name [params] body)
;;
;; The body must return a Sexp value. Quasiquote (`) makes this easy:
;;
;;   `(add-i64 ~x 1)
;;
;; The backtick (`) quotes the expression as a syntax tree.
;; The tilde (~) unquotes a variable, splicing its value into the tree.
;;
;; Without quasiquote you would have to manually construct Sexp values:
;;   (SexpList (SCons (SexpSym "add-i64") (SCons x (SCons (SexpInt 1) SNil))))
;;
;; Quasiquote is syntactic sugar for exactly that construction.
;;
;; Macros are expanded before type checking, so they can generate any
;; valid code -- new function calls, let bindings, if expressions, etc.

;; --- A simple macro: increment ---

;; my-inc emits an addition; the generated expression runs at runtime.
;; When you write (my-inc 41), the compiler replaces it with (add-i64 41 1).
;; The template's free add-i64 reference resolves in the macro's defining
;; module, including its imports (spec/09-macros.md §9.8). A same-named caller
;; local cannot capture it. The syntax inserted by ~x keeps the caller's
;; context; an absent template name does not fall back to that context.
(defmacro my-inc [x]
  `(add-i64 ~x 1))

(defn check-inc []
  (my-inc 41))                                           ;; -> 42

;; REPL exercise (enter each line in a fresh session using examples/lib,
;; not as batch source). First enter the my-inc declaration above:
;;   /type (my-inc 41)
;;   /type (defn hidden [] 1)
;;   hidden
;; The first prints :primitives/Int. /type refuses a definition; hidden
;; remains undefined. Type inspection does not save a definition.
;; /expand (my-inc 41) shows the bound name primitives/add-i64. A template
;; name with several candidates keeps its spelling and a defining-module note.
;;
;; Generated-definition exercise, in a second fresh session:
;;   (defmacro two [] '(begin (defn p [] 1) (defn q [] 2)))
;;   (two)
;;   (defn p [] 9)
;;   (p)
;;   (two)
;;   (defmacro two [] '(defn p [] 1))
;;   (two)
;;   (q)
;; Direct replacement is refused and p stays 1. Identical-call re-entry
;; succeeds. After the macro changes, re-entry that would drop q is refused;
;; q stays 2. The diagnostic names the dropped definition q and any macros
;; kept in effect. Macro checkpoints are not rolled back: `two` now has its
;; new one-definition body, although p and q retain their earlier values.
;; Inspect user.cl in the two exercise: the authored macro and one (two)
;; call are saved, not expanded defns, and the refused (defn p [] 9) is absent.
;; Before quitting, restore the original two-definition macro above. Quit,
;; restart the same session, then call (p) and (q): they return 1 and 2.
;; Saved source is re-expanded on restart; restoring the macro makes that
;; source describe both names again. See spec/09-macros.md §9.6.1 and
;; repl/spec.md §§15.4, 15.6, 18 for ownership and persistence.

;; A checkpoint is needed when a generated macro must expand a later call.
;; In a fresh session, this contrast forces that checkpoint before refusal:
;;   (defmacro factory [] '(begin (defmacro a [] '7) (defmacro b [] '2) (a)))
;;   (factory)
;;   (defmacro factory [] '(begin (defmacro a [] '9) (a)))
;;   (factory)
;;   (a)
;;   (b)
;; The second factory call is refused for dropping b; a returns 9 and b
;; returns 2. The diagnostic distinguishes dropped b from retained a.
;; Restore factory's original body before restarting this separate exercise.
;;
;; A begin processes its members in order and stops at the first failure:
;;   (begin (defn kept [] 7) (add-i64 true 1) (defn skipped [] 9))
;;   (kept)
;;   (skipped)
;; In a fresh REPL, kept returns 7; the type error prevents skipped from
;; being defined. Earlier successful members remain (spec §9.6.1).

;; --- Control flow macros ---

;; when: evaluate body if condition is true, return 0 otherwise.
;; This is a common pattern -- turn a two-branch if into a one-branch form.
(defmacro when [cond body]
  `(if ~cond ~body 0))

;; unless: the opposite of when
(defmacro unless [cond body]
  `(if ~cond 0 ~body))

(defn check-when-true []
  (when true 42))                                        ;; -> 42

(defn check-when-false []
  (when false 42))                                       ;; -> 0

(defn check-unless []
  (unless false 99))                                     ;; -> 99

;; --- Boolean logic macros ---

;; Short-circuit AND: if a is false, don't evaluate b
(defmacro my-and [a b]
  `(if ~a ~b false))

;; Short-circuit OR: if a is true, don't evaluate b
(defmacro my-or [a b]
  `(if ~a true ~b))

(defn check-and-tt []
  (if (my-and true true) 1 0))                           ;; -> 1

(defn check-and-tf []
  (if (my-and true false) 1 0))                          ;; -> 0

(defn check-and-ft []
  (if (my-and false true) 1 0))                          ;; -> 0

(defn check-or-ff []
  (if (my-or false false) 1 0))                          ;; -> 0

(defn check-or-ft []
  (if (my-or false true) 1 0))                           ;; -> 1

;; --- Macros that generate let bindings ---

;; with-double deliberately introduces the name `doubled` for body to use.
;; This is intentional capture: an outer `doubled` is shadowed in body.
;; The template inserts x twice, so its expression is evaluated twice;
;; introducing a let does not by itself prevent duplicated evaluation.
(defmacro with-double [x body]
  `(let [doubled (add-i64 ~x ~x)] ~body))

;; A private temporary uses a generated name. In a template, value# means
;; "a private name; I do not care what it is". Every value# in this template
;; is the same name, and doubled# is another. A call nested inside another
;; call gets different names, so the two cannot clash.
;; x occurs once, so it is evaluated once. body keeps its caller's bindings.
(defmacro add-double [x body]
  `(let [value# ~x
         doubled# (add-i64 value# value#)]
     (add-i64 doubled# ~body)))

;; To see the names, enter add-double in a REPL session as above, then:
;;   /expand (add-double 1 (add-double 2 3))
;; The outer and inner calls bind different names. Their spelling is the
;; compiler's choice, so do not write code that depends on it.
;;
;; Generated names have two limits:
;;   (defn helper [] `(add-i64 value# 1))
;; is refused where value# is written. The notation belongs to a macro call,
;; so it is legal only in a template directly in a defmacro body, not in a
;; defn or in an fn inside the macro. A helper function that needs the name
;; takes it as an argument from the macro.
;;   (defmacro split [x]
;;     (let [use `(add-i64 value# 1)]
;;       `(let [value# ~x] ~use)))
;; is accepted, but the call (split 3) fails with an undefined variable: the
;; two templates are separate, so each value# is a different name. Name it
;; once and insert that name in both:
;;   (defmacro joined [x]
;;     (let [n `value#
;;           use `(add-i64 ~n 1)]
;;       `(let [~n ~x] ~use)))
;; Now (joined 3) returns 4.

(defn check-with-double []
  (let [doubled 7]
    (if (eq-i64 (add-double 21 doubled) 49)
      (with-double 21 doubled)                           ;; -> 42, shadows 7
      0)))

;; Declaration boundaries (spec §9.2): `[x & rest]` is valid, and rest
;; receives syntax as an (SList Sexp). The rest name must be last and must
;; be a simple symbol: `[x & rest y]` and `[& [a b]]` are rejected.
;; A macro body returns syntax, not the runtime value of that syntax:
;; `(defmacro bad [x] 42)` is rejected, as are `[] 42` and `[& xs] 42`.
;; Nullary and rest-only declarations are checked even before any call.
;; `[x] x` returns the supplied syntax directly; `[x] `(add-i64 ~x 1)` builds new syntax.

;; --- Macros that nest other forms ---

;; A macro that computes the sum of three values using nested add-i64
(defmacro add3 [a b c]
  `(add-i64 ~a (add-i64 ~b ~c)))

(defn check-add3 []
  (add3 10 20 30))                                       ;; -> 60

;; A macro that clamps a value to zero or above
(defmacro max-zero [x]
  `(if (lt-i64 ~x 0) 0 ~x))

(defn check-max-zero-neg []
  (max-zero (sub-i64 0 7)))                              ;; -> 0

(defn check-max-zero-pos []
  (max-zero 5))                                          ;; -> 5

;; --- Multi-clause macros ---

;; Macros can have multiple clauses, dispatched by argument count.
;; The first matching clause wins.
(defmacro my-sum
  ([a] `(add-i64 ~a 0))
  ([a b] `(add-i64 ~a ~b))
  ([a b c] `(add-i64 ~a (add-i64 ~b ~c))))

(defn check-sum-1 []
  (my-sum 42))                                           ;; -> 42

(defn check-sum-2 []
  (my-sum 20 22))                                        ;; -> 42

(defn check-sum-3 []
  (my-sum 10 12 20))                                     ;; -> 42

;; Visibility still applies across modules (spec/09-macros.md §9.3.4).
;; A public macro cannot grant its caller access to a private macro in the
;; defining module: expansion outside that module's subtree is refused.
;; Qualifying the private name does not grant access.

;; --- Macros composing with other macros ---

;; Macros can expand to code that uses other macros.
;; The compiler re-expands until no macros remain.
(defmacro inc-twice [x]
  `(my-inc (my-inc ~x)))

(defn check-inc-twice []
  (inc-twice 40))                                        ;; -> 42

;; --- Macros with ADTs ---

;; Macros work with any language feature, including ADTs
(deftype (Option a) None (Some [:a val]))

(defmacro some-or [opt default]
  `(match ~opt [(Some v) v None ~default]))

(defn check-some-or-some []
  (some-or (Some 42) 0))                                 ;; -> 42

(defn check-some-or-none []
  (some-or None 99))                                     ;; -> 99

;; Expected exit: 19, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-inc) 42) 1 0)
            (if (eq-i64 (check-when-true) 42) 1 0))
          (add-i64 (if (eq-i64 (check-when-false) 0) 1 0)
            (if (eq-i64 (check-unless) 99) 1 0)))
        (add-i64 (add-i64 (if (eq-i64 (check-and-tt) 1) 1 0)
            (if (eq-i64 (check-and-tf) 0) 1 0))
          (add-i64 (if (eq-i64 (check-and-ft) 0) 1 0)
            (add-i64 (if (eq-i64 (check-or-ff) 0) 1 0)
              (if (eq-i64 (check-or-ft) 1) 1 0)))))
      (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-with-double) 42) 1 0)
            (if (eq-i64 (check-add3) 60) 1 0))
          (add-i64 (if (eq-i64 (check-max-zero-neg) 0) 1 0)
            (add-i64 (if (eq-i64 (check-max-zero-pos) 5) 1 0)
              (if (eq-i64 (check-sum-1) 42) 1 0))))
        (add-i64 (add-i64 (if (eq-i64 (check-sum-2) 42) 1 0)
            (if (eq-i64 (check-sum-3) 42) 1 0))
          (add-i64 (if (eq-i64 (check-inc-twice) 42) 1 0)
            (add-i64 (if (eq-i64 (check-some-or-some) 42) 1 0)
              (if (eq-i64 (check-some-or-none) 99) 1 0))))))))
