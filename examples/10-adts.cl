;; 10-adts.cl -- Algebraic data types with fields
;;
;; 06-enums.cl introduced enum types (deftype with nullary constructors).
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
;; Values are heap-allocated and reference-counted. Constructors are
;; called like functions.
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

;; Expected: 7 + 60 + 42 + 99 + 7 + 0 + 30 + 20 = 265
;; The process EXIT CODE is the low byte of that sum: 265 mod 256 = 9.
(defn main []
  ;; Lift the combined result with the built-in function pure, giving main
  ;; an (IO Int) result. The runtime uses the Int's low byte as the exit code.
  (pure
    (add-i64 (check-point)
      (add-i64 (check-triple)
        (add-i64 (check-option-some)
          (add-i64 (check-option-none)
            (add-i64 (check-make-some)
              (add-i64 (check-origin)
                (add-i64 (check-either)
                         (check-pair))))))))))
