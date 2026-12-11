;; 23-definition-ordering.cl -- Forward references in one compilation cluster
;;
;; A file's non-macro definitions form one compilation cluster. Functions,
;; types, traits, and implementations can refer to one another before their
;; definitions appear in the source. This lets you arrange a program around
;; its callers, with the helpers below them.
;;
;; Each function name has one defn in the cluster. Writing a second defn
;; for the same name rejects the cluster; it does not replace the first:
;;
;;   (defn step [x] (add-i64 x 1))
;;   (defn step [x] (mul-i64 x 3))  ;; Illegal together in one file.
;;
;; Live replacement happens across separate REPL inputs, after the earlier
;; authored definition has been committed. A macro-generated name belongs
;; to its generating call; a direct defn cannot replace it. Example 27's
;; REPL exercise explores that boundary. Source order inside a file differs:
;; all the calls below use the one definition of each name.
;;
;; Expected exit code: 7, one per passing check.

;; --- A caller before its helper ---

;; step need not have appeared yet for twice to use it.
(defn twice [x] (step (step x)))
(defn step [x] (mul-i64 x 3))

(defn check-direct []
  (if (eq-i64 (step 2) 6) 1 0))

(defn check-forward-call []
  (if (eq-i64 (twice 2) 18) 1 0))

;; --- Forward references through a dependency chain ---

;; Both links point forward: top calls mid, and mid calls base.
(defn top [] (add-i64 (mid) 100))
(defn mid [] (add-i64 (base) 10))
(defn base [] 2)

(defn check-forward-chain []
  (if (eq-i64 (top) 112) 1 0))

;; --- Callers before a trait implementation ---

;; The traits and product types from examples 20 and 22 participate in
;; the same cluster. These callers can use size before its Box impl.
(deftrait Sized
  (size [x] Int))

(deftype Box [:Int n])

(defn boxed-size [b] (size b))
(defn twice-boxed-size [b] (add-i64 (boxed-size b) (boxed-size b)))

(impl Sized Box
  (defn size [b] (mul-i64 (Box.n b) 10)))

(defn check-impl-direct []
  (if (eq-i64 (size (Box 5)) 50) 1 0))

(defn check-impl-forward-call []
  (if (eq-i64 (boxed-size (Box 5)) 50) 1 0))

(defn check-impl-forward-chain []
  (if (eq-i64 (twice-boxed-size (Box 5)) 100) 1 0))

;; --- One generalised helper, independent concrete uses ---

(deftrait Describe
  (describe [x] Int))
(impl Describe Int
  (defn describe [x] (str-len (int-to-string x))))
(impl Describe Float
  (defn describe [x] (str-len (float-to-string x))))

;; Both calls depend on describe-any, written below them. The helper is
;; generalised before either use, so its first use does not pin it to Int.
(defn check-independent-types []
  (if (eq-i64 (add-i64 (describe-any 12345) (describe-any 2.5)) 8) 1 0))
(defn describe-any [x] (describe x))

;; main returns the seven pass counts using the pure entry-point recipe from 01.
(defn main []
  (pure
    (add-i64 (check-direct)
      (add-i64 (check-forward-call)
        (add-i64 (check-forward-chain)
          (add-i64 (check-impl-direct)
            (add-i64 (check-impl-forward-call)
                     (add-i64 (check-impl-forward-chain)
                              (check-independent-types)))))))))
