;; 26-method-import -- Dispatch reaches the METHOD, not the trait
;;
;; Examples 20/21/22 declared traits and dispatched their methods with the
;; trait in scope. This example shows the subtler rule (spec/07-traits.md
;; §7.11.2): to CALL a trait method you only need the METHOD in
;; scope -- the trait itself need NOT be imported.
;;
;; A method reference carries the method's fully-qualified identity, and that
;; identity names the one trait that declares it (and its home module). So
;; reaching the method reaches everything dispatch needs: the compiler roots
;; resolution at the method's home and finds the matching impl by key on
;; (method identity, concrete type). Impl coherence is global -- the impl need
;; not be separately visible at the call site.
;;
;;   Declaration reaches the TRAIT; dispatch reaches the METHOD.
;;
;; (Declaring an impl is different: slot 1 of `(impl Describe ...)` must
;; resolve the trait, §7.11.2 edge (d). A bare `Describe` resolves only where
;; it is declared or imported, which is why the two main impls live in
;; main/traits.cl. The last section declares one more impl here, through a
;; qualified trait reference. This entry module never imports `Describe`.)

;; Load the helper module main/traits.cl (module main.traits).
(mod traits)

;; The entry module names the primitives it uses (a subdirectory entry is its
;; own project root, so it inherits no ancestor prelude -- keeps the example
;; free-standing, spec/08-modules.md §8.3).
(import [primitives [Int pure add-i64 mul-i64 eq-i64]])

;; Import the METHODS `describe` and `blank`, plus the two TYPES -- but NOT the
;; trait `Describe`. This is the whole point: `Describe` is never in this
;; module's scope, yet every call below dispatches.
(import [main.traits [describe blank home-value Shape Circle]])

;; --- Unary dispatch: the argument's concrete type selects the impl ---

;; `describe` on a Shape runs the Shape impl -> side count.
(defn check-unary-shape []
  (if (eq-i64 (describe (Shape 7)) 7) 1 0))              ;; -> 1

;; The SAME method name on a Circle runs the Circle impl -> r*r. One imported
;; method, two impls, dispatch chosen by the argument type.
(defn check-unary-circle []
  (if (eq-i64 (describe (Circle 4)) 16) 1 0))           ;; -> 1

;; --- Nullary return-type dispatch: the EXPECTED TYPE selects the impl ---

;; `blank` takes no argument, so nothing about the call fixes which impl runs.
;; A `:Type` annotation supplies the expected return type, and THAT drives the
;; dispatch. Here the let-binding annotation `:Shape` picks Shape's `blank`
;; (which yields `(Shape 3)`), so `describe` then reads 3.
(defn check-nullary-shape []
  (if (eq-i64 (let [x :Shape (blank)] (describe x)) 3) 1 0))   ;; -> 1

;; The annotation can also sit inline directly on the dispatch call: `:Circle`
;; binds the following form `(blank)`, picking Circle's `blank` -> `(Circle 5)`,
;; and `describe` reads 5*5 = 25.
(defn check-nullary-circle []
  (if (eq-i64 (describe :Circle (blank)) 25) 1 0))            ;; -> 1

;; --- Declaring an impl with a qualified trait reference ---

;; `Describe` is not in scope here, so a bare `(impl Describe Square ...)`
;; would not resolve. The module-qualified reference `main.traits/Describe`
;; resolves on its own, so this module can implement the trait for its own
;; type without importing the trait.
(deftype Square [:Int side])

(impl main.traits/Describe Square
  (defn describe [s] (let [n (Square.side s)] (mul-i64 n n)))
  (defn blank [] (Square 2)))

;; The imported method `describe` dispatches to the impl declared here.
(defn check-local-impl []
  (if (eq-i64 (describe (Square 3)) 9) 1 0))                  ;; -> 1

;; An impl's same-named helper cannot capture an inherited default.
(defn- home-helper [] 99)
(defn check-default-home []
  (if (eq-i64 (home-value (Square 3)) 42) 1 0))

;; Coherence belongs to the whole program: a second module cannot provide
;; another Describe impl for Square. A REPL session also counts as one
;; program, even if the two declaring modules have no common importer.
;; Calling describe on a fresh type with no impl is refused; method import
;; supplies the method identity, never a fallback implementation.

;; Sum of pass counts: 1 + 1 + 1 + 1 + 1 + 1 = 6. Every sub-test contributes 1 on
;; success, so any dispatch regression lowers the exit code below 6.
(defn main []
  (pure
    (add-i64 (check-unary-shape)
      (add-i64 (check-unary-circle)
        (add-i64 (check-nullary-shape)
          (add-i64 (check-nullary-circle)
                   (add-i64 (check-local-impl)
                            (check-default-home))))))))
