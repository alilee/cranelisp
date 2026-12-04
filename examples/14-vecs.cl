;; 14-vecs.cl -- Vec: growable arrays
;;
;; Vec is a heap-allocated growable array type. Elements are stored
;; contiguously in memory for fast indexed access.
;;
;; Creating a Vec:
;;   [1 2 3]         ;; Vec literal with 3 elements
;;   []              ;; Empty Vec
;;
;; Vec primitives:
;;   (vec-len v)       ;; Number of elements
;;   (vec-get v i)     ;; Some element at index i (0-based), or None
;;   (vec-set v i x)   ;; Some updated Vec, or None for an invalid index
;;   (vec-push v x)    ;; Return new Vec with x appended
;;
;; Vec is polymorphic: [1 2 3] has type (Vec Int),
;; ["a" "b"] has type (Vec String), etc.
;;
;; vec-set and vec-push use copy-on-write: if the Vec has only one
;; reference, mutation happens in-place for efficiency.
;;
;; The vec primitives are also ordinary VALUES: they can be passed to
;; higher-order functions like any user-defined function (see the
;; "Vec operations as ordinary values" section below).
;;
;; Expected exit code: 81 — the process exit status is a single byte, so
;; the sum of sub-test results (593) is reported as its low byte,
;; 593 mod 256 = 81. (Several earlier examples wrap the same way; 05 is
;; the first.)

(import [primitives [None Some split join]])

;; As in 11, the caller chooses a policy for None. These small numeric
;; demonstrations use zero; vec-get itself never invents a missing element.
(defn get-or-default [opt fallback]
  (match opt [(Some x) x None fallback]))

;; --- Basic operations ---

;; Create and measure
(defn check-literal []
  (vec-len [10 20 30 40 50]))

;; Access elements by index
(defn check-get []
  (let [v [10 20 30]]
    (add-i64 (get-or-default (vec-get v 0) 0)
             (add-i64 (get-or-default (vec-get v 1) 0)
                      (get-or-default (vec-get v 2) 0)))))

;; Replace an element
(defn check-set []
  (let [original [10 20 30]]
    (match (vec-set original 1 99)
      [(Some updated) (if (eq-i64 (get-or-default (vec-get original 1) 0) 20)
                        (get-or-default (vec-get updated 1) 0)
                        0)
       None 0])))

;; Append an element
(defn check-push []
  (let [v (vec-push [1 2] 3)]
    (add-i64 (vec-len v) (get-or-default (vec-get v 2) 0))))

;; Invalid indices include negatives and the length itself. Failed updates
;; return None, with no updated vector inside; the original remains usable.
(defn check-bounds []
  (let [v [10 20]]
    (add-i64 (match (vec-get v -1) [None 1 (Some _) 0])
      (add-i64 (match (vec-get v 2) [None 1 (Some _) 0])
        (add-i64 (match (vec-set v -1 99) [None 1 (Some _) 0])
          (match (vec-set v 2 99)
            [None (match (vec-get v 1)
                    [(Some x) (if (eq-i64 x 20) 1 0) None 0])
             (Some _) 0]))))))

;; --- Building Vecs incrementally ---

;; Start empty and push elements
(defn check-from-empty []
  (vec-len (vec-push (vec-push (vec-push [] 1) 2) 3)))

;; Chain multiple sets
(defn check-set-chain []
  (match (vec-set [0 0 0] 0 1)
    [None 0
     (Some a) (match (vec-set a 1 2)
                [None 0
                 (Some b) (match (vec-set b 2 3)
                            [None 0
                             (Some v) (add-i64 (get-or-default (vec-get v 0) 0)
                                        (add-i64 (get-or-default (vec-get v 1) 0)
                                                 (get-or-default (vec-get v 2) 0)))])])]))

;; --- Vecs as function arguments ---

(defn sum-first-two [v]
  (add-i64 (get-or-default (vec-get v 0) 0)
           (get-or-default (vec-get v 1) 0)))

(defn check-as-arg []
  (sum-first-two [100 200 300]))

;; --- Vec operations as ordinary values ---

;; The vec primitives are first-class: a name like `vec-get` is an
;; ordinary function value, so it can be passed to a higher-order
;; function just like a user-defined one (higher-order functions are
;; example 13's capability).
;;
;; `apply2` below is one generic helper, and it is used at two different
;; vec primitives: `vec-get` (index in, Option out) and `vec-push`
;; (element in, Vec out). Each call site instantiates it at that
;; primitive's own type.

(defn apply2 [f v x] (f v x))
(defn apply3 [f v i x] (f v i x))

;; Passing vec-get preserves its result type: (vec-get [7 8 9] 1) = (Some 8).
(defn check-get-as-value []
  (get-or-default (apply2 vec-get [7 8 9] 1) 0))

;; Pass vec-set: replace index 0 with 40, then read it back.
(defn check-set-as-value []
  (match (apply3 vec-set [1 2 3] 0 40)
    [(Some v) (get-or-default (vec-get v 0) 0)
     None 0]))

;; Pass vec-push: append a fourth element, then measure.
(defn check-push-as-value []
  (vec-len (apply2 vec-push [1 2 3] 4)))

;; --- Vecs in ADTs ---

(deftype (Pair a b) (MkPair [:a fst :b snd]))

(defn check-vec-in-adt []
  (match (MkPair [10 20] 42)
    [(MkPair v n) (add-i64 (get-or-default (vec-get v 1) 0) n)]))

;; --- Unicode strings as vectors of scalar values (09) ---
;; Splitting once avoids repeatedly scanning a UTF-8 string with char-at.
;; Empty separators yield scalars only; nonempty separators keep empty pieces.
(defn check-split []
  (let [scalars (split "aé🦀" "")
        pieces (split ",é,,🦀," ",")]
    (if (eq-i64 (vec-len scalars) 3)
      (if (str-eq (get-or-default (vec-get scalars 1) "missing") "é")
        (if (eq-i64 (vec-len (split "" "")) 0)
          (if (eq-i64 (vec-len pieces) 5)
            (if (str-eq (join "," pieces) ",é,,🦀,") 1 0)
            0)
          0)
        0)
      0)))

;; --- Summing results ---

;; Expected: 5 + 60 + 99 + 6 + 3 + 6 + 300 + 62 + 8 + 40 + 4 = 593
;; Exit code is the low byte of main's return: 593 mod 256 = 81.
(defn main []
  ;; Lift the combined result with the built-in function pure, giving main
  ;; an (IO Int) result. The runtime uses the Int's low byte as the exit code.
  (pure
    (if (eq-i64 (add-i64 (check-bounds) (check-split)) 5)
      (add-i64 (check-literal)
        (add-i64 (check-get)
          (add-i64 (check-set)
            (add-i64 (check-push)
              (add-i64 (check-from-empty)
                (add-i64 (check-set-chain)
                  (add-i64 (check-as-arg)
                    (add-i64 (check-vec-in-adt)
                      (add-i64 (check-get-as-value)
                        (add-i64 (check-set-as-value)
                                 (check-push-as-value)))))))))))
      0)))
