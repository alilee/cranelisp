;; num/int.cl — Int operations
;;
;; Integer-specific functions built on the Int primitives. Division and
;; remainder return `(Option Int)`: `None` for a zero divisor, and for
;; `quot`, `Int.MIN / -1` (spec §12.7.3). Quotients truncate toward zero.
;;
;; Spec: plan-stdlib.md §3.3

(import [prelude []])
(import [primitives [*]])

(defn quot "Integer quotient truncated toward zero; None for a zero divisor or Int.MIN / -1"
  [:Int a :Int b] :(Option Int)
  (div-i64 a b))

;; `Int.MIN rem -1` is 0, as Cranelift's `srem` defines it, so only a zero
;; divisor fails; `div-i64` alone would also refuse that pair.
(defn rem "Integer remainder with the dividend's sign (truncated division); None for a zero divisor"
  [:Int a :Int b] :(Option Int)
  (if (eq-i64 b -1) (Some 0)
    (match (div-i64 a b)
      [(Some q) (Some (sub-i64 a (mul-i64 q b)))
       None     None])))

(defn abs "Absolute value of an integer"
  [:Int x] :Int
  (if (lt-i64 x 0) (sub-i64 0 x) x))

(defn sign "Sign of an integer: -1, 0, or 1"
  [:Int x] :Int
  (if (lt-i64 x 0) -1
    (if (gt-i64 x 0) 1 0)))

(defn negate "Negate an integer"
  [:Int x] :Int
  (sub-i64 0 x))

(defn even? "Test if an integer is even"
  [:Int x] :Bool
  (eq-i64 (bit-and x 1) 0))

(defn odd? "Test if an integer is odd"
  [:Int x] :Bool
  (eq-i64 (bit-and x 1) 1))

(defn min-int "Return the smaller of two integers"
  [:Int a :Int b] :Int
  (if (lt-i64 a b) a b))

(defn max-int "Return the larger of two integers"
  [:Int a :Int b] :Int
  (if (gt-i64 a b) a b))

(defn clamp "Clamp an integer to the range [lo, hi]"
  [:Int x :Int lo :Int hi] :Int
  (if (lt-i64 x lo) lo
    (if (gt-i64 x hi) hi x)))

;; ── Self-tests ───────────────────────────────────────────────────────
;; Backing file `num/int/test.cl`: exercises the Int helpers with
;; the in-language harness.

(mod- test)  ;; body in int/test.cl (extraction-stable backing file, spec §8.2.5)
