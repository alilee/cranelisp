;; 02-booleans.cl -- Boolean literals, comparisons, and conditionals
;;
;; Booleans are true or false. Comparison primitives return Bool.
;; Comparison primitives:
;;   eq-i64, lt-i64, gt-i64, le-i64, ge-i64  (Int -> Int -> Bool)
;;   not                                      (Bool -> Bool)
;;
;; The if expression: (if condition then-expr else-expr)
;; Both branches must have the same type. Condition must be Bool.

;; Encode booleans as integers for the result (1 = true, 0 = false)
(defn bool-to-int [b] (if b 1 0))

;; Each `check-` function below is one check whose result `main` adds up.
;; The names avoid the `test-` prefix on purpose: a `test-` function is a
;; test the compiler can discover and run, which example 19 teaches.

;; Equality
(defn check-eq [] (bool-to-int (eq-i64 5 5)))

;; Inequality (not equal)
(defn check-neq [] (bool-to-int (not (eq-i64 1 2))))

;; Less than
(defn check-lt [] (bool-to-int (lt-i64 2 3)))

;; Greater than
(defn check-gt [] (bool-to-int (gt-i64 5 3)))

;; Less than or equal
(defn check-le [] (bool-to-int (le-i64 3 3)))

;; Greater than or equal
(defn check-ge [] (bool-to-int (ge-i64 4 5)))

;; Nested if: classify a number as positive (1), zero (0), or negative (-1)
(defn sign [n]
  (if (lt-i64 n 0)
    -1
    (if (eq-i64 n 0) 0 1)))

;; Expected exit: 9, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-eq) 1) 1 0)
          (if (eq-i64 (check-neq) 1) 1 0))
        (add-i64 (if (eq-i64 (check-lt) 1) 1 0)
          (if (eq-i64 (check-gt) 1) 1 0)))
      (add-i64 (add-i64 (if (eq-i64 (check-le) 1) 1 0)
          (if (eq-i64 (check-ge) 0) 1 0))
        (add-i64 (if (eq-i64 (sign 42) 1) 1 0)
          (add-i64 (if (eq-i64 (sign 0) 0) 1 0)
            (if (eq-i64 (sign -7) -1) 1 0)))))))
