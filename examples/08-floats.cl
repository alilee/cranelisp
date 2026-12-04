;; 08-floats.cl -- Float literals and arithmetic
;;
;; Cranelisp floats are IEEE 754 double-precision (64-bit) values.
;; The core language exposes monomorphic named primitives for float
;; operations:
;;   add-f64, sub-f64, mul-f64, div-f64
;;   eq-f64, lt-f64, gt-f64, le-f64, ge-f64
;;
;; Int and Float are separate types. You cannot mix them in the same
;; primitive call -- (add-i64 1 1.5) is a type error.
;;
;; Since a batch program's exit code is an Int, this example uses float
;; comparisons to produce Bool results, then converts to Int for output.

;; Helper: convert Bool to Int for aggregation
(defn bool-to-int [b] (if b 1 0))

;; Basic float arithmetic checks
;; 1.5 + 2.5 = 4.0, so (eq-f64 (add-f64 1.5 2.5) 4.0) is true
(defn check-add []
  (bool-to-int (eq-f64 (add-f64 1.5 2.5) 4.0)))

;; 10.0 - 3.5 = 6.5
(defn check-sub []
  (bool-to-int (eq-f64 (sub-f64 10.0 3.5) 6.5)))

;; 3.0 * 4.0 = 12.0
(defn check-mul []
  (bool-to-int (eq-f64 (mul-f64 3.0 4.0) 12.0)))

;; 10.0 / 2.0 = 5.0
(defn check-div []
  (bool-to-int (eq-f64 (div-f64 10.0 2.0) 5.0)))

;; Float comparisons
(defn check-lt [] (bool-to-int (lt-f64 1.0 2.0)))
(defn check-gt [] (bool-to-int (gt-f64 3.0 2.0)))
(defn check-le [] (bool-to-int (le-f64 2.0 2.0)))
(defn check-ge [] (bool-to-int (ge-f64 2.0 1.0)))

;; Negation via subtraction from zero (no float-neg primitive)
(defn check-neg []
  (bool-to-int (eq-f64 (sub-f64 0.0 3.14) -3.14)))

;; A float function: compute the area of a circle (pi * r * r)
;; We approximate pi as 3.14159 and check a known case: r=1.0
(defn circle-area [r]
  (mul-f64 3.14159 (mul-f64 r r)))

(defn check-area []
  (bool-to-int (gt-f64 (circle-area 1.0) 3.0)))

;; IEEE boundaries produce Float values, not Option or exceptions.
;; Positive / zero is infinity; negative / zero is negative infinity.
;; Zero / zero is NaN. NaN is unequal even to itself, so do not test it with =.
(defn check-infinity []
  (bool-to-int (gt-f64 (div-f64 1.0 0.0) 1000000.0)))

(defn check-negative-infinity []
  (bool-to-int (lt-f64 (div-f64 -1.0 0.0) -1000000.0)))

(defn check-nan []
  (let [nan (div-f64 0.0 0.0)]
    (bool-to-int (not (eq-f64 nan nan)))))

;; Every sub-test asserts a TRUE proposition, so each correct result
;; contributes 1. A regression that breaks any float op or comparison
;; drops a 1 to 0, lowering the exit code below the expected total.
;; Expected: ten ordinary checks + three IEEE boundary checks = 13
(defn main []
  ;; Lift the combined result with the built-in function pure, giving main
  ;; an (IO Int) result. The runtime uses the Int's low byte as the exit code.
  (pure
    (add-i64 (check-add)
      (add-i64 (check-sub)
        (add-i64 (check-mul)
          (add-i64 (check-div)
            (add-i64 (check-lt)
              (add-i64 (check-gt)
                (add-i64 (check-le)
                  (add-i64 (check-ge)
                    (add-i64 (check-neg)
                             (add-i64 (check-area)
                               (add-i64 (check-infinity)
                                 (add-i64 (check-negative-infinity) (check-nan)))))))))))))))
