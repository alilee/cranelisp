;; L-B1 entry 10: RP-1 Option access. Subject/control differ only in step's
;; never-taken arms, including failure arms for vec-get and vec-set. Shared
;; helpers contain no mixed nullary/boxed match result that could cancel 0917.
(import [primitives [*]])
(deftype Item (A [:Int a]) (B [:Int b]))
(deftype Box [:(Vec Item) items])
(defn item-at [bx i] (match bx [(Box items) (vec-get items i)]))
(defn set-item [bx i it] (match bx [(Box items) (vec-set items i it)]))
(defn subject-step [bx i d]
  (match (item-at bx i)
    [None None
     (Some it) (match it
       [(A x) (if (eq-i64 x d) None
         (match (set-item bx i (A d))
           [None None (Some items) (Some (Box items))]))
        (B x) None])]))
(defn subject-loop [bx n acc]
  (if (eq-i64 n 0) acc
    (match (subject-step bx 0 5)
      [(Some b2) (subject-loop bx (sub-i64 n 1) (add-i64 acc 1)) None -91])))
(defn control-step [bx i d]
  (match (item-at bx i)
    [None (Some bx)
     (Some it) (match it
       [(A x) (if (eq-i64 x d) (Some bx)
         (match (set-item bx i (A d))
           [None (Some bx) (Some items) (Some (Box items))]))
        (B x) (Some bx)])]))
(defn control-loop [bx n acc]
  (if (eq-i64 n 0) acc
    (match (control-step bx 0 5)
      [(Some b2) (control-loop bx (sub-i64 n 1) (add-i64 acc 1)) None -91])))
(defn main [] (primitives/pure
  (add-i64 (subject-loop (Box [(A 1) (A 2) (A 3)]) 100 0)
           (control-loop (Box [(A 1) (A 2) (A 3)]) 100 0))))
