;; Arithmetic, equality and ordering traits earned by 20-traits.cl.
;; Import explicitly, for example (import [operators [Num + *]]).
;; Its declarations use the default-method mechanism taught there.
;; It is an examples-local recap, not the standard library. See README.md.

;; --- Num: addition, subtraction and multiplication (20-traits.cl) ----------------

(deftrait Num
  (+ [a b] self)
  (- [a b] self)
  (* [a b] self))

(impl Num Int
  (defn + [a b] (add-i64 a b))
  (defn - [a b] (sub-i64 a b))
  (defn * [a b] (mul-i64 a b)))

(impl Num Float
  (defn + [a b] (add-f64 a b))
  (defn - [a b] (sub-f64 a b))
  (defn * [a b] (mul-f64 a b)))

;; Fractional division preserves Float. Integer division returns Option Int
;; through div-i64, as taught in 11; it cannot satisfy this signature.
(deftrait Fractional
  (/ [a b] self))

(impl Fractional Float
  (defn / [a b] (div-f64 a b)))

;; --- Eq: equality, dispatched by type (20-traits.cl) ------------------

(deftrait Eq
  (= [a b] Bool)
  (!= [a b] (not (= a b))))

(impl Eq Int
  (defn = [a b] (eq-i64 a b))
  (defn != [a b] (not (eq-i64 a b))))

(impl Eq Float
  (defn = [a b] (eq-f64 a b))
  (defn != [a b] (not (eq-f64 a b))))

(impl Eq Bool
  (defn = [a b] (eq-bool a b))
  (defn != [a b] (not (eq-bool a b))))

(impl Eq String
  (defn = [a b] (str-eq a b))
  (defn != [a b] (not (str-eq a b))))

;; --- Ord: ordering (20-traits.cl) -------------------------------------

(deftrait Ord
  (< [a b] Bool)
  (> [a b] Bool)
  (<= [a b] (not (> a b)))
  (>= [a b] (not (< a b))))

(impl Ord Int
  (defn < [a b] (lt-i64 a b))
  (defn > [a b] (lt-i64 b a))
  (defn <= [a b] (not (lt-i64 b a)))
  (defn >= [a b] (not (lt-i64 a b))))

(impl Ord Float
  (defn < [a b] (lt-f64 a b))
  (defn > [a b] (lt-f64 b a))
  (defn <= [a b] (not (lt-f64 b a)))
  (defn >= [a b] (not (lt-f64 a b))))
