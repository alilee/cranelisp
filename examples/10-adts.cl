;; 10-adts.cl -- Algebraic data types with fields
;;
;; 09-enums.cl introduced enum types (deftype with nullary constructors).
;; This example adds data constructors -- variants that carry values.
;;
;; Product types (all-in-one constructor with named, typed fields):
;;   (deftype Point [:Int x :Int y])
;;   Constructor: (Point 3 4) creates a Point value.
;;
;; Sum types (multiple constructors, some with fields):
;;   (deftype (Option a) None (Some [:a val]))
;;   None is a nullary constructor (no fields).
;;   (Some 42) is a data constructor carrying one field.
;;   The (Option a) syntax makes it polymorphic -- a can be any type.
;;
;; Polymorphic products state every type parameter and field type:
;;   (deftype (Pair a b) [:a first :b second])
;;
;; Constructors with fields create reference-counted heap blocks; they are
;; called like functions. Here, None is a bare tag and (Some 42) is a block.
;; For a mixed type like Option, field-less variants use tags only when EVERY
;; such tag fits the implementation's inline range. Otherwise ALL values of
;; that type are blocks, including low-numbered field-less variants.
;; The required inline range includes at least tags 0–1,023; it may be larger.
;; All-field-less enums, as in 09, use tags without that bound.
;; See spec/12-runtime.md §12.1.4 and spec/appendix-c-nfr.md §C.6.2.
;; The worked results below check values, not allocation counts.
;;
;; Reading one product field uses a generated Type.field accessor.
;; Sum-constructor payload labels do not generate accessors: use match to
;; distinguish None from Some and bind the payload. Example 11 develops that.

(deftype Point [:Int x :Int y])

(defn get-x [p] (Point.x p))
(defn get-y [p] (Point.y p))

;; Create a point and compute x + y
(defn check-point []
  (let [p (Point 3 4)]
    (add-i64 (get-x p) (get-y p))))

;; A product type with three fields
(deftype Triple [:Int a :Int b :Int c])

(defn sum-triple [t]
  (match t [(Triple a b c) (add-i64 a (add-i64 b c))]))

(defn check-triple []
  (sum-triple (Triple 10 20 30)))

;; A polymorphic sum type: Option
(deftype (Option a) None (Some [:a val]))

;; Unwrap with a default for None
(defn unwrap-or [opt default]
  (match opt
    [(Some x) x
     None     default]))

(defn check-option-some []
  (unwrap-or (Some 42) 0))

(defn check-option-none []
  (unwrap-or None 99))

;; Constructors are values -- they can be returned from functions
(defn make-some [x] (Some x))

(defn check-make-some []
  (unwrap-or (make-some 7) 0))

;; Functions that return an ADT
(defn origin [] (Point 0 0))

(defn check-origin []
  (add-i64 (get-x (origin)) (get-y (origin))))

;; A sum type with two data constructors
(deftype (Either a b) (Left [:a left-val]) (Right [:b right-val]))

(defn get-either [e]
  (match e
    [(Left x)  x
     (Right y) y]))

(defn check-either []
  (add-i64 (get-either (Left 10)) (get-either (Right 20))))

;; A polymorphic product with two independently typed fields
(deftype (Pair a b) [:a first :b second])

(defn sum-pair [p]
  (match p [(Pair a b) (add-i64 a b)]))

(defn check-pair []
  (sum-pair (Pair 5 15)))

;; Expected exit: 8, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-point) 7) 1 0)
          (if (eq-i64 (check-triple) 60) 1 0))
        (add-i64 (if (eq-i64 (check-option-some) 42) 1 0)
          (if (eq-i64 (check-option-none) 99) 1 0)))
      (add-i64 (add-i64 (if (eq-i64 (check-make-some) 7) 1 0)
          (if (eq-i64 (check-origin) 0) 1 0))
        (add-i64 (if (eq-i64 (check-either) 30) 1 0)
          (if (eq-i64 (check-pair) 20) 1 0))))))
