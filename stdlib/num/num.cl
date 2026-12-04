;; num/num.cl — Num and Fractional traits and primitive impls
;;
;; `Num` carries the arithmetic every numeric type supports: `+`, `-`, `*`.
;; `Fractional` carries `/`, which this library offers only where division is
;; total: `Float`, under IEEE 754.
;;
;; `Int` has no `/`. Integer division fails for a zero divisor and for
;; `Int.MIN / -1`, and a `self`-typed method cannot report that failure
;; (spec §7.7.1 leaves the choice to each library; §12.7.3 makes the primitive
;; return `Option`). Integer division is `num.int/quot`, which returns the
;; primitive's `(Option Int)`, matching Clojure's `quot`.
;;
;; Spec: 07-traits.md §7.5, §7.7.1; 12-runtime.md §12.7.3

(import [prelude []])
(import [primitives [*]])

(deftrait Num
  (+ [a b] self)
  (- [a b] self)
  (* [a b] self))

(deftrait Fractional
  (/ [a b] self))

(impl Num Int
  (defn + [a b] (add-i64 a b))
  (defn - [a b] (sub-i64 a b))
  (defn * [a b] (mul-i64 a b)))

(impl Num Float
  (defn + [a b] (add-f64 a b))
  (defn - [a b] (sub-f64 a b))
  (defn * [a b] (mul-f64 a b)))

(impl Fractional Float
  (defn / [a b] (div-f64 a b)))

;; ── Self-tests ───────────────────────────────────────────────────────
;; Backing file `num/num/test.cl` (module `num.num.test`).

(mod- test)
