;; num/num/test.cl — self-tests for num.num (module num.num.test)
;;
;; Separate backing file (extraction-stable per spec §8.2.5). Parent declares
;; `(mod- test)`. Results are checked with the comparison primitives, so an
;; `Eq Float` defect cannot mask an arithmetic one; infinity is recognised by
;; absorbing an addition and by its sign, which neither zero nor NaN satisfies.

(import [super [Num Fractional + - * /]])
(import [testing.assertions [assert-eq assert-true check]])
(import [primitives [Option Some None String add-f64 eq-f64 gt-f64 lt-f64]])

(defn test-int-add [] :(Option String)
  (assert-eq 5 (+ 2 3)))

(defn test-int-sub [] :(Option String)
  (assert-eq 1 (- 4 3)))

(defn test-int-mul [] :(Option String)
  (assert-eq 6 (* 2 3)))

(defn test-float-add [] :(Option String)
  (assert-true (eq-f64 3.75 (+ 1.5 2.25))))

(defn test-float-sub [] :(Option String)
  (assert-true (eq-f64 -0.75 (- 1.5 2.25))))

(defn test-float-mul [] :(Option String)
  (assert-true (eq-f64 3.375 (* 1.5 2.25))))

(defn test-float-div [] :(Option String)
  (assert-true (eq-f64 3.5 (/ 7.0 2.0))))

(defn test-float-div-by-zero-is-positive-infinity [] :(Option String)
  (let [x (/ 1.0 0.0)]
    (check (assert-true (eq-f64 x (add-f64 x 1.0)))
           (assert-true (gt-f64 x 0.0)))))

(defn test-float-negative-div-by-zero-is-negative-infinity [] :(Option String)
  (let [x (/ -1.0 0.0)]
    (check (assert-true (eq-f64 x (add-f64 x 1.0)))
           (assert-true (lt-f64 x 0.0)))))
