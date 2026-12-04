;; collections/vec.cl — Vec utility functions and construction macro
;;
;; Higher-level operations on Vec, built on the primitives:
;;   vec-len, vec-get, vec-set, vec-push
;;
;; Also provides the `vec` construction macro.
;;
;; Spec: plan-stdlib.md §3.3

(import [prelude []])
(import [primitives [*]])

;; Macro body uses qualified macros/ name so expansion is independent
;; of the call-site's imports (spec §9.1.3).
(defmacro vec "Construct a vec from elements" [&elems]
  (macros/SexpBracket elems))

;; ── Curated Clojure-aligned Vec verbs ────────────────────────────────
;; These wrap the raw `vec-*` primitives behind Clojure names so callers
;; never need the bare primitive. All four stay module-qualified: the bare
;; names are reserved until a collection trait owns them (spec §11.4a).
;; `get` and `assoc` keep the primitives' `Option` results: `None` for an
;; index below zero or at least the length (spec §12.7.2.1).

(defn count "Number of elements in a Vec"
  [v] :Int
  (vec-len v))

(defn get "Some element at index i (0-indexed), or None when i is out of range"
  [v :Int i]
  (vec-get v i))

(defn conj "Return a Vec with x appended (Clojure conj, Vec end)"
  [v x]
  (vec-push v x))

(defn assoc "Some Vec with index i set to x, or None when i is out of range"
  [v :Int i x]
  (vec-set v i x))

;; The loops below walk an index from one end, so `vec-get`'s `None` marks
;; exactly the end of the Vec and terminates the walk.

(defn vec-map "Apply a function to each element of a Vec"
  [f v]
  (vec-map-loop f v 0 []))

(defn- vec-map-loop "Tail-recursive helper for vec-map"
  [f v :Int i acc]
  (match (vec-get v i)
    [(Some x) (vec-map-loop f v (add-i64 i 1) (vec-push acc (f x)))
     None     acc]))

(defn vec-filter "Keep only elements satisfying the predicate"
  [pred v]
  (vec-filter-loop pred v 0 []))

(defn- vec-filter-loop "Tail-recursive helper for vec-filter"
  [pred v :Int i acc]
  (match (vec-get v i)
    [(Some x) (if (pred x)
                (vec-filter-loop pred v (add-i64 i 1) (vec-push acc x))
                (vec-filter-loop pred v (add-i64 i 1) acc))
     None     acc]))

(defn vec-reduce "Reduce a Vec to a single value with a function and initial accumulator"
  [f init v]
  (vec-reduce-loop f init v 0))

(defn- vec-reduce-loop "Tail-recursive helper for vec-reduce"
  [f acc v :Int i]
  (match (vec-get v i)
    [(Some x) (vec-reduce-loop f (f acc x) v (add-i64 i 1))
     None     acc]))

(defn vec-reverse "Reverse a Vec"
  [v]
  (vec-reverse-loop v (sub-i64 (vec-len v) 1) []))

(defn- vec-reverse-loop "Tail-recursive helper for vec-reverse"
  [v :Int i acc]
  (match (vec-get v i)
    [(Some x) (vec-reverse-loop v (sub-i64 i 1) (vec-push acc x))
     None     acc]))

(defn vec-any? "Test if any element of a Vec satisfies the predicate"
  [pred v]
  (vec-any-loop pred v 0))

(defn- vec-any-loop "Tail-recursive helper for vec-any?"
  [pred v :Int i]
  (match (vec-get v i)
    [(Some x) (if (pred x) true (vec-any-loop pred v (add-i64 i 1)))
     None     false]))

(defn vec-all? "Test if all elements of a Vec satisfy the predicate"
  [pred v]
  (vec-all-loop pred v 0))

(defn- vec-all-loop "Tail-recursive helper for vec-all?"
  [pred v :Int i]
  (match (vec-get v i)
    [(Some x) (if (pred x) (vec-all-loop pred v (add-i64 i 1)) false)
     None     true]))

(defn vec-for-each "Apply a function to each element for side effects, return unit"
  [f v]
  (vec-for-each-loop f v 0))

(defn- vec-for-each-loop "Tail-recursive helper for vec-for-each"
  [f v :Int i]
  (match (vec-get v i)
    [(Some x) (let [_ (f x)]
                (vec-for-each-loop f v (add-i64 i 1)))
     None     0]))

(defn vec-zip-with "Combine two Vecs element-wise with a function, stopping at the shorter"
  [f va vb]
  (vec-zip-loop f va vb 0 []))

(defn- vec-zip-loop "Tail-recursive helper for vec-zip-with"
  [f va vb :Int i acc]
  (match (vec-get va i)
    [(Some a) (match (vec-get vb i)
                [(Some b) (vec-zip-loop f va vb (add-i64 i 1) (vec-push acc (f a b)))
                 None     acc])
     None     acc]))

;; The explicit loop is deliberate: a `(vec-reduce vec-push va vb)` body has
;; failed composed use (`(count (vec-concat …))`) and empty-vec typechecking.
;; The `test-vec-concat-*` rows in vec/test.cl guard both.
(defn vec-concat "Concatenate two Vecs"
  [va vb]
  (vec-concat-loop va vb 0))

(defn- vec-concat-loop "Tail-recursive helper for vec-concat"
  [acc vb :Int i]
  (match (vec-get vb i)
    [(Some x) (vec-concat-loop (vec-push acc x) vb (add-i64 i 1))
     None     acc]))

(defn vec-flatten "Flatten a Vec of Vecs into a single Vec"
  [vv]
  (vec-reduce vec-concat [] vv))

;; ── range (eager) ────────────────────────────────────────────────────
;; `(range lo hi)` builds the eager Vec [lo, lo+1, …, hi-1] — HALF-OPEN
;; (inclusive lo, EXCLUSIVE hi), matching Clojure's `(range start end)`.
;; Empty when hi <= lo. `range` is not a reserved verb, and curating it here
;; does not put a bare `map`/`reduce` in the prelude (spec §11.4a).

(defn range "Eager Vec of ints [lo, hi) — inclusive lo, exclusive hi"
  [:Int lo :Int hi] :(Vec Int)
  (range-loop lo hi []))

(defn- range-loop "Tail-recursive helper for range"
  [:Int i :Int hi acc] :(Vec Int)
  (if (ge-i64 i hi) acc
    (range-loop (add-i64 i 1) hi (vec-push acc i))))

;; ── Self-tests ───────────────────────────────────────────────────────
;; Backing file `collections/vec/test.cl`: exercises the curated Clojure
;; verbs (count/get/conj/assoc) and the vec combinators with the harness.

(mod- test)
