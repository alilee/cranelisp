;; 22-adt-traits.cl -- Implementing traits for algebraic data types
;;
;; Example 20 introduced traits (Num, Eq, Ord) for primitive types.
;; Example 21 showed how to define custom traits like Display and
;; implement them for user-defined types.
;;
;; This example focuses on implementing Eq and Display for algebraic
;; data types -- enum types and data-carrying sum types. These are
;; the patterns that a derive macro would automate:
;;
;;   - Eq for enums: match constructor identity
;;   - Eq for mixed sum types: match constructor identity, then compare payload
;;     fields when both values select the same data constructor
;;   - Display for enums: return the constructor name as a string
;;   - Display for data types: format as "Name(field1 field2 ...)"
;;
;; Each trait impl uses match to dispatch on constructors.

(import [operators [Eq =]])
(import [display [Display show]])

;; === Part 1: Enum types (nullary constructors only) ===

;; A simple three-variant enum
(deftype Color Red Green Blue)

;; Eq for an enum: match the first argument, then check the second.
;; Each arm matches a specific constructor pair.
(impl Eq Color
  (defn = [a b]
    (match a
      [Red   (match b [Red true   _ false])
       Green (match b [Green true _ false])
       Blue  (match b [Blue true  _ false])])))

;; Display for an enum: return the name as a string literal.
(impl Display Color
  (defn show [c]
    (match c
      [Red   "Red"
       Green "Green"
       Blue  "Blue"])))

;; Tests for Color Eq
(defn check-color-eq-same []
  (if (= Red Red) 1 0))                             ;; -> 1

(defn check-color-eq-diff []
  (if (= Red Blue) 1 0))                            ;; -> 0

(defn check-color-eq-all []
  ;; Verify each constructor equals itself
  (if (= Red Red)
    (if (= Green Green)
      (if (= Blue Blue) 1 0)
      0)
    0))                                              ;; -> 1

;; Tests for Color Display
(defn check-color-show-red []
  (if (str-eq (show Red) "Red") 1 0))               ;; -> 1

(defn check-color-show-green []
  (if (str-eq (show Green) "Green") 1 0))            ;; -> 1

(defn check-color-show-blue []
  (if (str-eq (show Blue) "Blue") 1 0))              ;; -> 1

;; === Part 2: An enum with more variants ===

(deftype Suit Clubs Diamonds Hearts Spades)

(impl Eq Suit
  (defn = [a b]
    (match a
      [Clubs    (match b [Clubs true    _ false])
       Diamonds (match b [Diamonds true _ false])
       Hearts   (match b [Hearts true   _ false])
       Spades   (match b [Spades true   _ false])])))

(impl Display Suit
  (defn show [s]
    (match s
      [Clubs    "Clubs"
       Diamonds "Diamonds"
       Hearts   "Hearts"
       Spades   "Spades"])))

(defn check-suit-eq []
  (if (= Hearts Hearts) 1 0))                       ;; -> 1

(defn check-suit-neq []
  (if (= Clubs Spades) 1 0))                        ;; -> 0

(defn check-suit-show []
  (if (str-eq (show Diamonds) "Diamonds") 1 0))      ;; -> 1

;; === Part 3: Data-carrying sum type ===

;; A monomorphic sum type with a mix of nullary and data constructors.
;; This is the pattern used for an optional Int, as in example 11.
(deftype MaybeInt MissInt (HasInt [:Int val]))

;; Eq for a mixed type: nullary = nullary, data = data with field comparison.
(impl Eq MaybeInt
  (defn = [a b]
    (match a
      [MissInt  (match b [MissInt true _ false])
       (HasInt x) (match b [(HasInt y) (eq-i64 x y) _ false])])))

;; Display: nullary prints as name, data prints as "Name(value)"
(impl Display MaybeInt
  (defn show [m]
    (match m
      [MissInt  "MissInt"
       (HasInt x) (str-concat "HasInt(" (str-concat (int-to-string x) ")"))])))

;; Tests for MaybeInt Eq
(defn check-maybe-miss-eq []
  (if (= MissInt MissInt) 1 0))                     ;; -> 1

(defn check-maybe-has-eq []
  (if (= (HasInt 42) (HasInt 42)) 1 0))              ;; -> 1

(defn check-maybe-has-neq []
  (if (= (HasInt 1) (HasInt 2)) 1 0))                ;; -> 0

(defn check-maybe-mixed-neq []
  (if (= (HasInt 1) MissInt) 1 0))                   ;; -> 0

;; Tests for MaybeInt Display
(defn check-maybe-show-miss []
  (if (str-eq (show MissInt) "MissInt") 1 0))        ;; -> 1

(defn check-maybe-show-has []
  (if (str-eq (show (HasInt 42)) "HasInt(42)") 1 0)) ;; -> 1

;; === Part 4: Product type with fields ===

;; A simple product type (single constructor, multiple fields)
(deftype Point [:Int x :Int y])

(impl Eq Point
  (defn = [a b]
    (match a
      [(Point ax ay)
       (match b
         [(Point bx by)
          (if (eq-i64 ax bx) (eq-i64 ay by) false)])])))

(impl Display Point
  (defn show [p]
    (match p
      [(Point x y)
       (str-concat "Point("
         (str-concat (int-to-string x)
           (str-concat " "
             (str-concat (int-to-string y) ")"))))])))

;; Tests for Point Eq
(defn check-point-eq-same []
  (if (= (Point 3 4) (Point 3 4)) 1 0))             ;; -> 1

(defn check-point-eq-diff []
  (if (= (Point 3 4) (Point 5 6)) 1 0))             ;; -> 0

(defn check-point-eq-partial []
  (if (= (Point 3 4) (Point 3 5)) 1 0))             ;; -> 0

;; Tests for Point Display
(defn check-point-show []
  (if (str-eq (show (Point 3 4)) "Point(3 4)") 1 0))  ;; -> 1

(defn check-point-show-neg []
  (if (str-eq (show (Point (sub-i64 0 1) 0)) "Point(-1 0)") 1 0))  ;; -> 1

;; === Part 5: Using trait-dispatched equality in functions ===

;; With Eq defined, we can write functions that use = on our types.
(defn find-color [target c1 c2 c3]
  (if (= target c1) 1
    (if (= target c2) 2
      (if (= target c3) 3 0))))

(defn check-find-color []
  (find-color Green Red Green Blue))                 ;; -> 2

;; Combine show with string operations
(defn describe-point [p]
  (str-concat "The point is " (show p)))

(defn check-describe []
  (str-len (describe-point (Point 3 4))))            ;; -> 23 ("The point is Point(3 4)")

;; === Part 6: One constrained impl, several nested instantiations ===

;; The :Display constraint attaches to the payload type variable a.
;; At each call, show on the payload selects that payload's own impl.
;; The impl must work for every a admitted by :Display. Its body cannot
;; force a to Int, for example by replacing (show x) with (int-to-string x).
;; This also holds for an unconstrained target (Box a): a stays abstract
;; while the impl body is checked (spec/07-traits.md §7.3.5).
(deftype (Box a) [:a value])

(impl Display (Box :Display a)
  (defn show [box]
    (match box
      [(Box x) (str-concat "Box(" (str-concat (show x) ")"))])))

;; The outer Box's show re-enters the same impl at (Box Color), then
;; reaches Color's show. A Point payload takes a different concrete path.
;; This finite impl re-entry is allowed (spec §3.10). It does not permit
;; a recursive defn to call itself at a different type: function recursion
;; remains monomorphic. Unbounded impl instantiation is a type error.
(defn check-nested-display []
  (if (str-eq (show (Box (Box Red))) "Box(Box(Red))")
    (str-eq (show (Box (Point 3 4))) "Box(Point(3 4))")
    false))

;; Expected exit: 23, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-color-eq-same) 1) 1 0)
            (if (eq-i64 (check-color-eq-diff) 0) 1 0))
          (add-i64 (if (eq-i64 (check-color-eq-all) 1) 1 0)
            (add-i64 (if (eq-i64 (check-color-show-red) 1) 1 0)
              (if (eq-i64 (check-color-show-green) 1) 1 0))))
        (add-i64 (add-i64 (if (eq-i64 (check-color-show-blue) 1) 1 0)
            (add-i64 (if (eq-i64 (check-suit-eq) 1) 1 0)
              (if (eq-i64 (check-suit-neq) 0) 1 0)))
          (add-i64 (if (eq-i64 (check-suit-show) 1) 1 0)
            (add-i64 (if (eq-i64 (check-maybe-miss-eq) 1) 1 0)
              (if (eq-i64 (check-maybe-has-eq) 1) 1 0)))))
      (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-maybe-has-neq) 0) 1 0)
            (add-i64 (if (eq-i64 (check-maybe-mixed-neq) 0) 1 0)
              (if (eq-i64 (check-maybe-show-miss) 1) 1 0)))
          (add-i64 (if (eq-i64 (check-maybe-show-has) 1) 1 0)
            (add-i64 (if (eq-i64 (check-point-eq-same) 1) 1 0)
              (if (eq-i64 (check-point-eq-diff) 0) 1 0))))
        (add-i64 (add-i64 (if (eq-i64 (check-point-eq-partial) 0) 1 0)
            (add-i64 (if (eq-i64 (check-point-show) 1) 1 0)
              (if (eq-i64 (check-point-show-neg) 1) 1 0)))
          (add-i64 (if (eq-i64 (check-find-color) 2) 1 0)
            (add-i64 (if (eq-i64 (check-describe) 23) 1 0)
              (if (eq-i64 (if (check-nested-display) 1 0) 1) 1 0))))))))
