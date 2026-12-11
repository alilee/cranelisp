;; 36-lazy-seq.cl -- Lazy sequences with thunked tails
;;
;; Ordinary evaluation is eager: argument expressions are evaluated before
;; the call, with sequential left-to-right behavior (spec §12.4.1). A closure
;; is a value; evaluating it does not evaluate its body.
;; A lazy sequence defers computation using thunks (zero-argument
;; closures). The Seq type has two constructors:
;;
;;   SeqNil                          -- empty sequence
;;   (SeqCons head (fn [] ...rest))  -- head value + thunked tail
;;
;; The tail is a closure that produces the next Seq when called.
;; This means infinite sequences are representable -- only the
;; elements you consume are ever computed.
;;
;; Producers create lazy sequences:
;;   range-from n    -- n, n+1, n+2, ... (infinite)
;;   iterate f x     -- x, (f x), (f (f x)), ... (infinite)
;;   repeat x        -- x, x, x, ... (infinite)
;;
;; Consumers force evaluation:
;;   seq-take n s    -- collect first n elements into a Vec
;;   seq-reduce f init s  -- left fold over a finite sequence
;;
;; This example defines the Seq type and operations inline.
;; The standard library provides these in the seq module.

(import [primitives [None Some]])

;; --- The Seq type ---

(deftype (Seq a)
  SeqNil
  (SeqCons [:a head :(Fn [] (Seq a)) rest]))

;; --- Producers ---

;; Infinite sequence of integers: n, n+1, n+2, ...
(defn range-from [:Int n]
  (SeqCons n (fn [] (range-from (add-i64 n 1)))))

;; Infinite sequence: x, (f x), (f (f x)), ...
(defn iterate [f x]
  (SeqCons x (fn [] (iterate f (f x)))))

;; Infinite constant sequence: x, x, x, ...
(defn repeat [x]
  (SeqCons x (fn [] (repeat x))))

;; --- Consumers ---

;; Take the first n elements into a Vec
(defn seq-take [:Int n s]
  (seq-take-acc n s []))

(defn seq-take-acc [:Int n s acc]
  (if (le-i64 n 0) acc
    (match s
      [SeqNil acc
       (SeqCons h t) (seq-take-acc (sub-i64 n 1) (t) (vec-push acc h))])))

;; Left fold over a (finite) lazy sequence
(defn seq-reduce [f init s]
  (match s
    [SeqNil init
     (SeqCons h t) (seq-reduce f (f init h) (t))]))

;; Drop the first n elements
(defn seq-drop [:Int n s]
  (if (le-i64 n 0) s
    (match s
      [SeqNil SeqNil
       (SeqCons _ t) (seq-drop (sub-i64 n 1) (t))])))

;; Get the nth element (0-indexed), keeping absence in the type as in 14.
(defn seq-nth [:Int n s]
  (if (lt-i64 n 0) None
    (match s
      [SeqNil None
       (SeqCons h t) (if (eq-i64 n 0) (Some h) (seq-nth (sub-i64 n 1) (t)))])))

;; Numeric checks choose zero for an absent result, as in 14.
(defn get-or-zero [opt]
  (match opt [(Some x) x None 0]))

;; Fold a collected Vec, stopping when indexing reports no next element.
(defn sum-vec [v :Int i]
  (match (vec-get v i)
    [None 0
     (Some x) (add-i64 x (sum-vec v (add-i64 i 1)))]))

;; Apply a function to each element (lazy)
(defn seq-map [f s]
  (match s
    [SeqNil SeqNil
     (SeqCons h t) (SeqCons (f h) (fn [] (seq-map f (t))))]))

;; --- Tests ---

;; Take 5 from range-from 0: [0, 1, 2, 3, 4]
;; Sum = 0+1+2+3+4 = 10
(defn check-range-take []
  (let [v (seq-take 5 (range-from 0))]
    (sum-vec v 0)))                                      ;; -> 10

;; Sum first 10 integers (1..10) via reduce
;; 1+2+3+4+5+6+7+8+9+10 = 55
(defn check-range-reduce []
  (seq-reduce (fn [acc x] (add-i64 acc x)) 0
    (seq-take-as-seq 10 (range-from 1))))                   ;; -> 55

;; Helper: take n elements but return as a Seq (not Vec)
(defn seq-take-as-seq [:Int n s]
  (if (le-i64 n 0) SeqNil
    (match s
      [SeqNil SeqNil
       (SeqCons h t) (SeqCons h (fn [] (seq-take-as-seq (sub-i64 n 1) (t))))])))

;; iterate: powers of 2 (1, 2, 4, 8, 16, 32, ...)
;; 6th element (index 5) = Some 32; an empty sequence or negative index is None.
(defn check-iterate []
  (match (seq-nth 0 :(Seq Int) SeqNil)
    [None (match (seq-nth -1 (range-from 0))
            [None (get-or-zero (seq-nth 5 (iterate (fn [x] (mul-i64 x 2)) 1)))
             (Some _) 0])
     (Some _) 0]))                                        ;; -> 32

;; repeat: constant sequence
;; Take 3 of (repeat 7), sum = 21
(defn check-repeat []
  (let [v (seq-take 3 (repeat 7))]
    (sum-vec v 0)))                                      ;; -> 21

;; seq-map: double each element of range
;; range-from 1 => 1,2,3,4,5,...
;; seq-map double => 2,4,6,8,10,...
;; take 4 => [2,4,6,8], sum = 20
(defn check-seq-map []
  (let [doubled (seq-map (fn [x] (mul-i64 x 2)) (range-from 1))
        v (seq-take 4 doubled)]
    (sum-vec v 0)))                                      ;; -> 20

;; seq-drop: skip first 5, then take element
;; range-from 0 => 0,1,2,3,4,5,6,...
;; drop 5 => 5,6,7,...
;; nth 0 => 5
(defn check-drop []
  (get-or-zero (seq-nth 0 (seq-drop 5 (range-from 0)))))  ;; -> 5

;; Composition: map then take
;; iterate (* 3) from 1 => 1, 3, 9, 27, 81, ...
;; take 4 => [1, 3, 9, 27], sum = 40
(defn check-compose []
  (let [powers (iterate (fn [x] (mul-i64 x 3)) 1)
        v (seq-take 4 powers)]
    (sum-vec v 0)))                                      ;; -> 40

;; Expected exit: 7, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (if (eq-i64 (check-range-take) 10) 1 0)
        (add-i64 (if (eq-i64 (check-range-reduce) 55) 1 0)
          (if (eq-i64 (check-iterate) 32) 1 0)))
      (add-i64 (add-i64 (if (eq-i64 (check-repeat) 21) 1 0)
          (if (eq-i64 (check-seq-map) 20) 1 0))
        (add-i64 (if (eq-i64 (check-drop) 5) 1 0)
          (if (eq-i64 (check-compose) 40) 1 0))))))
