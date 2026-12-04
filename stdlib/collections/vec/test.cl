;; collections/vec/test.cl — self-tests for collections.vec (module
;; collections.vec.test)
;;
;; Separate backing file (extraction-stable per spec §8.2.5). Parent declares
;; `(mod- test)`. Exercises the curated Clojure verbs (count/get/conj/assoc),
;; the vec combinators, and the new eager `range` (gap G3). Vec values reduce
;; to Int scalars (count/vec-reduce) or `(Option Int)` (get) for assert-eq.

(import [super [count get conj assoc range vec-map vec-filter vec-reduce vec-reverse vec-concat
                vec-flatten vec-any? vec-all? vec-zip-with]])
(import [testing.assertions [assert-eq]])
(import [primitives [Option Some None String Int Vec add-i64 mul-i64 eq-i64 gt-i64]])

(defn test-count [] :(Option String)
  (assert-eq 3 (count [1 2 3])))

(defn test-get [] :(Option String)
  (assert-eq (Some 20) (get [10 20 30] 1)))

(defn test-conj-grows [] :(Option String)
  (assert-eq 4 (count (conj [1 2 3] 4))))

(defn test-conj-appends-end [] :(Option String)
  (assert-eq (Some 9) (get (conj [1 2 3] 9) 3)))

(defn test-get-past-end-is-none [] :(Option String)
  (assert-eq None (get [10 20 30] 3)))

(defn test-get-negative-is-none [] :(Option String)
  (assert-eq None (get [10 20 30] -1)))

(defn test-assoc-sets [] :(Option String)
  (assert-eq (Some 99)
    (match (assoc [1 2 3] 1 99)
      [(Some v) (get v 1)
       None     None])))

(defn test-assoc-keeps-other-elements [] :(Option String)
  (assert-eq (Some 3)
    (match (assoc [1 2 3] 1 99)
      [(Some v) (get v 2)
       None     None])))

(defn test-assoc-at-length-is-none [] :(Option String)
  (assert-eq 0
    (match (assoc [1 2 3] 3 99)
      [(Some _) 1
       None     0])))

(defn test-vec-map [] :(Option String)
  (assert-eq (Some 4) (get (vec-map (fn [x] (mul-i64 x 2)) [1 2 3]) 1)))

(defn test-vec-filter [] :(Option String)
  (assert-eq 2 (count (vec-filter (fn [x] (gt-i64 x 1)) [1 2 3]))))

(defn test-vec-reduce [] :(Option String)
  (assert-eq 6 (vec-reduce (fn [acc x] (add-i64 acc x)) 0 [1 2 3])))

(defn test-vec-reverse [] :(Option String)
  (assert-eq (Some 1) (get (vec-reverse [1 2 3]) 2)))

;; vec-concat. The composed shapes (count/get over the result) and the
;; empty-vec rows guard the explicit loop body in vec.cl: a
;; `(vec-reduce vec-push va vb)` body has failed both. The `:(Vec Int)` pins
;; are not needed by the loop body.
(defn test-vec-concat-length [] :(Option String)
  (assert-eq 5 (count (vec-concat [1 2] [3 4 5]))))

(defn test-vec-concat-order [] :(Option String)
  (assert-eq (Some 3) (get (vec-concat [1 2] [3 4 5]) 2)))

(defn test-vec-concat-empty-left [] :(Option String)
  (assert-eq (Some 7) (get (vec-concat :(Vec Int) [] [7 8]) 0)))

(defn test-vec-concat-empty-right [] :(Option String)
  (assert-eq 2 (count (vec-concat [1 2] :(Vec Int) []))))

;; vec-flatten
(defn test-vec-flatten-count [] :(Option String)
  (assert-eq 6 (count (vec-flatten [[1 2] [3] [4 5 6]]))))

(defn test-vec-flatten-order [] :(Option String)
  (assert-eq (Some 4) (get (vec-flatten [[1 2] [3] [4 5 6]]) 3)))

(defn test-vec-flatten-skips-empty-inner [] :(Option String)
  (assert-eq (Some 7) (get (vec-flatten [:(Vec Int) [] [7] []]) 0)))

(defn test-vec-flatten-empty-outer [] :(Option String)
  (assert-eq 0 (count (vec-flatten :(Vec (Vec Int)) []))))

;; range — G3
(defn test-range-count [] :(Option String)
  (assert-eq 5 (count (range 0 5))))

(defn test-range-exclusive-hi [] :(Option String)
  (assert-eq (Some 4) (get (range 0 5) 4)))

(defn test-range-start-offset [] :(Option String)
  (assert-eq (Some 3) (get (range 3 7) 0)))

(defn test-range-empty [] :(Option String)
  (assert-eq 0 (count (range 5 5))))

(defn test-range-feeds-reduce [] :(Option String)
  (assert-eq 10 (vec-reduce (fn [acc x] (add-i64 acc x)) 0 (range 0 5))))

;; vec-any? / vec-all? / vec-zip-with
(defn test-vec-any-finds-last [] :(Option String)
  (assert-eq true (vec-any? (fn [x] (eq-i64 x 3)) [1 2 3])))

(defn test-vec-any-empty-is-false [] :(Option String)
  (assert-eq false (vec-any? (fn [x] (eq-i64 x 3)) :(Vec Int) [])))

(defn test-vec-all-rejects-last [] :(Option String)
  (assert-eq false (vec-all? (fn [x] (gt-i64 x 1)) [3 2 1])))

(defn test-vec-all-empty-is-true [] :(Option String)
  (assert-eq true (vec-all? (fn [x] (gt-i64 x 1)) :(Vec Int) [])))

(defn test-vec-zip-with-stops-at-shorter [] :(Option String)
  (assert-eq 2 (count (vec-zip-with (fn [a b] (add-i64 a b)) [1 2 3] [10 20]))))

(defn test-vec-zip-with-combines [] :(Option String)
  (assert-eq (Some 22) (get (vec-zip-with (fn [a b] (add-i64 a b)) [1 2 3] [10 20]) 1)))

(defn test-vec-reverse-empty [] :(Option String)
  (assert-eq 0 (count (vec-reverse :(Vec Int) []))))
