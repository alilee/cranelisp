;; Test fixture: num/int.cl — minimal Int operations for e2e tests.
;; NOT a copy of stdlib/num/int.cl — only provides what tests need.

(defn rem "Integer remainder, or None for a zero divisor" [:Int a :Int b] :(Option Int)
  (if (eq-i64 b -1) (Some 0)
    (match (div-i64 a b) [None None (Some q) (Some (sub-i64 a (mul-i64 q b)))])))

(defn even? "Test if an integer is even" [:Int x] :Bool
  (eq-i64 (bit-and x 1) 0))

(defn odd? "Test if an integer is odd" [:Int x] :Bool
  (not (eq-i64 (bit-and x 1) 0)))
