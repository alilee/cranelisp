;; Pattern boundaries -- inspect constructors, then choose within an arm
;;
;; A pattern binds the immediate fields of one constructor. It cannot contain
;; another constructor pattern. Inspect another level with another match.
(import [primitives [Option Some None]])
(deftype Point [:Int x :Int y])

(defn sum-point [p]
  (match p [(Point x y) (add-i64 x y)]))

(defn sum-present [opt]
  (match opt
    [(Some p) (sum-point p)
     None 0]))

;; Scalar decisions use if. Literal patterns, or-patterns and arm guards are
;; not supported (spec §6.6). An if inside an arm decides after it matched;
;; it does not cause matching to continue with the next arm.
(defn positive-present [opt]
  (match opt
    [(Some n) (if (gt-i64 n 0) n 0)
     None 0]))

;; Read these as refusal exercises, one at a time in a scratch copy:
;;   (match (Some (Point 3 4)) [(Some (Point x y)) x None 0])
;;   (match (Some 3) [(Some 3) 1 None 0])
;;   (match (Some 3) [(Some n) when (gt-i64 n 0) n None 0])
;; The first nests a pattern, the second binds a literal, the third adds a
;; guard. Write a variable for each field and move the decision into the body.
;;
;; A match must also be exhaustive. Removing None below is refused at compile
;; time; absence is not an exceptional runtime path. A wildcard can cover it,
;; but would also conceal a newly added constructor from this match.

;; Expected exit: 4 (present, absent, positive, nonpositive).
(defn main []
  (pure
    (add-i64
      (add-i64 (if (eq-i64 (sum-present (Some (Point 3 4))) 7) 1 0)
               (if (eq-i64 (sum-present None) 0) 1 0))
      (add-i64 (if (eq-i64 (positive-present (Some 3)) 3) 1 0)
               (if (eq-i64 (positive-present (Some -3)) 0) 1 0)))))
