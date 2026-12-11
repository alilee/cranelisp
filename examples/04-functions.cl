;; 04-functions.cl -- Named functions with defn
;;
;; (defn name [param1 param2 ...] body)
;;
;; Functions can call other functions (including themselves).
;; A function can call one declared later in the same compilation cluster.
;; Example 23 explores forward references and duplicate definitions.
;; :Type constrains the immediately following form; it checks a type rather
;; than converting a value. Parameter annotations are optional when inference
;; has enough information: (defn f [:Int x] ...) pins x to Int. Example 10
;; uses the same notation for required field types; 29 is the capstone.

;; A function that doubles its argument
(defn double [x] (mul-i64 x 2))

;; A function with two parameters
(defn add [x y] (add-i64 x y))

;; A function using let for intermediate values
(defn sum-of-squares [a b]
  (let [a2 (mul-i64 a a)
        b2 (mul-i64 b b)]
    (add-i64 a2 b2)))

;; Functions can call other functions
(defn quadruple [x] (double (double x)))

;; A function with a type annotation on its parameter
(defn inc [:Int x] (add-i64 x 1))

;; Max of two integers using if
(defn max [a b]
  (if (gt-i64 a b) a b))

;; Min of two integers using if
(defn min [a b]
  (if (lt-i64 a b) a b))

;; Clamp a value to a range [lo, hi]
(defn clamp [val lo hi]
  (min (max val lo) hi))

;; Expected exit: 8, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (add-i64 (if (eq-i64 (double 21) 42) 1 0)
          (if (eq-i64 (add 3 4) 7) 1 0))
        (add-i64 (if (eq-i64 (sum-of-squares 3 4) 25) 1 0)
          (if (eq-i64 (quadruple 10) 40) 1 0)))
      (add-i64 (add-i64 (if (eq-i64 (inc 5) 6) 1 0)
          (if (eq-i64 (max 3 7) 7) 1 0))
        (add-i64 (if (eq-i64 (min 3 7) 3) 1 0)
          (if (eq-i64 (clamp 5 1 10) 5) 1 0))))))
