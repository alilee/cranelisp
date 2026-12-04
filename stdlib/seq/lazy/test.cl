;; seq/lazy/test.cl — self-tests for seq.lazy (module seq.lazy.test)
;;
;; Separate backing file (extraction-stable per spec §8.2.5). Parent declares
;; `(mod- test)`. Every public operation is covered. Results are compared as
;; whole lists; Vec results are converted by `as-list`, which does not use the
;; module's own `to-list`. Operations over infinite sequences are bounded by a
;; take, so a loss of laziness hangs the run rather than passing.

(import [super [Seq SeqNil SeqCons seq-empty? range-from iterate repeat cycle
                seq-map seq-filter seq-reduce seq-take seq-drop seq-nth
                take-while drop-while to-list to-vec take drop seq-zip-with]])
(import [collections.list [List Nil Cons list reverse]])
(import [collections.vec [vec-reduce]])
(import [testing.assertions [assert-eq assert-true assert-false]])
(import [primitives [Option Some None String Int Vec vec-len
                     add-i64 mul-i64 lt-i64 gt-i64]])

(defn- as-list "A Vec's elements as a List, in order"
  [v] :(List Int)
  (reverse (vec-reduce (fn [acc x] (Cons x acc)) Nil v)))

(defn- s152 "The finite sequence 1 5 2"
  [] :(Seq Int)
  (SeqCons 1 (fn [] (SeqCons 5 (fn [] (SeqCons 2 (fn [] SeqNil)))))))

(defn- below "Predicate: less than n"
  [:Int n] (fn [x] (lt-i64 x n)))

;; ── Predicates ─────────────────────────────────────────────────────────

(defn test-seq-empty-on-nil [] :(Option String)
  (assert-true (seq-empty? :(Seq Int) SeqNil)))

(defn test-seq-empty-false-on-cons [] :(Option String)
  (assert-false (seq-empty? (range-from 0))))

;; ── Producers ──────────────────────────────────────────────────────────

(defn test-iterate-applies-repeatedly [] :(Option String)
  (assert-eq (list 1 2 4 8) (as-list (seq-take 4 (iterate (fn [x] (mul-i64 x 2)) 1)))))

(defn test-repeat-is-constant [] :(Option String)
  (assert-eq (list 7 7 7) (as-list (seq-take 3 (repeat 7)))))

(defn test-cycle-wraps [] :(Option String)
  (assert-eq (list 1 2 1 2 1) (as-list (seq-take 5 (cycle [1 2])))))

(defn test-cycle-empty-is-empty [] :(Option String)
  (assert-eq 0 (vec-len (seq-take 3 (cycle :(Vec Int) [])))))

;; ── Core lazy operations ───────────────────────────────────────────────

(defn test-seq-map-over-finite [] :(Option String)
  (assert-eq (list 2 6 3) (to-list (seq-map (fn [x] (add-i64 x 1)) (s152)))))

(defn test-seq-map-is-lazy [] :(Option String)
  (assert-eq (list 10 20 30) (as-list (seq-take 3 (seq-map (fn [x] (mul-i64 x 10)) (range-from 1))))))

(defn test-seq-filter-keeps-matches-in-order [] :(Option String)
  (assert-eq (list 2 3 2) (as-list (seq-take 3 (seq-filter (fn [x] (gt-i64 x 1)) (cycle [1 2 1 3]))))))

(defn test-seq-filter-can-empty [] :(Option String)
  (assert-true (seq-empty? (seq-filter (fn [x] (gt-i64 x 9)) (s152)))))

(defn test-seq-reduce-folds-left [] :(Option String)
  (assert-eq (list 2 5 1) (seq-reduce (fn [acc x] (Cons x acc)) Nil (s152))))

(defn test-seq-reduce-empty-returns-init [] :(Option String)
  (assert-eq 42 (seq-reduce (fn [acc x] (add-i64 acc x)) 42 :(Seq Int) SeqNil)))

;; ── Consumers ──────────────────────────────────────────────────────────

(defn test-seq-take-stops-at-end [] :(Option String)
  (assert-eq (list 1 5 2) (as-list (seq-take 9 (s152)))))

(defn test-seq-drop-skips-prefix [] :(Option String)
  (assert-eq (list 4 5) (as-list (seq-take 2 (seq-drop 3 (range-from 1))))))

(defn test-seq-drop-past-end-is-empty [] :(Option String)
  (assert-true (seq-empty? (seq-drop 5 (s152)))))

(defn test-seq-nth-indexes-from-zero [] :(Option String)
  (assert-eq (Some 13) (seq-nth 3 (range-from 10))))

(defn test-seq-nth-past-end-is-none [] :(Option String)
  (assert-eq None (seq-nth 3 (s152))))

(defn test-take-while-stops-at-first-failure [] :(Option String)
  (assert-eq (list 1) (to-list (take-while (below 3) (s152)))))

(defn test-drop-while-keeps-rest-after-first-failure [] :(Option String)
  (assert-eq (list 5 2) (to-list (drop-while (below 3) (s152)))))

(defn test-drop-while-over-infinite [] :(Option String)
  (assert-eq (list 3 4) (as-list (seq-take 2 (drop-while (below 3) (range-from 1))))))

(defn test-to-list-keeps-order [] :(Option String)
  (assert-eq (list 1 2 3) (to-list (take-while (below 4) (range-from 1)))))

(defn test-to-vec-keeps-order [] :(Option String)
  (assert-eq (list 1 5 2) (as-list (to-vec (s152)))))

(defn test-take-matches-seq-take [] :(Option String)
  (assert-eq (list 5 6) (as-list (take 2 (range-from 5)))))

(defn test-drop-matches-seq-drop [] :(Option String)
  (assert-eq (list 5 2) (to-list (drop 1 (s152)))))

(defn test-seq-zip-with-combines-pairwise [] :(Option String)
  (assert-eq (list 11 13 15)
             (as-list (seq-take 3 (seq-zip-with (fn [a b] (add-i64 a b)) (range-from 1) (range-from 10))))))

(defn test-seq-zip-with-stops-at-shorter [] :(Option String)
  (assert-eq (list 1 6 4) (to-list (seq-zip-with (fn [a b] (add-i64 a b)) (s152) (range-from 0)))))
