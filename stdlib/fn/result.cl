;; fn/result.cl — Result type
;;
;; The Result type represents a computation that can succeed (Ok) or fail
;; (Err). Used for error handling without exceptions.
;;
;; `Result` is a library type: the compiler does not seed it, and nothing in
;; the language depends on it (spec §8.8.3). Its values render under this
;; module's path, `fn.result/Result`. The prelude re-exports `Result`, `Ok` and
;; `Err`. Its `Eq`, `Ord` and `Display` impls live here, with the type, and
;; follow `derive`: constructor declaration order (`Ok` < `Err`), then the
;; payload; `show` gives `Ok(1)`, `Err(bad)`.
;;
;; Spec: plan-stdlib.md §3.3

(import [prelude []])
(import [primitives [str-concat]])
(import [compare.eq [Eq =]])
(import [compare.ord [Ord <]])
(import [text.display [Display show]])

(deftype (Result a e) "Success or failure — (Ok val) or (Err err)"
  (Ok "Success value" [:a val])
  (Err "Failure value" [:e err]))

(impl Eq (Result :Eq a :Eq e)
  (defn = [x y]
    (match x
      [(Ok u) (match y [(Ok v) (= u v) _ false])
       (Err u) (match y [(Err v) (= u v) _ false])])))

(impl Ord (Result :Ord a :Ord e)
  (defn < [x y]
    (match x
      [(Ok u) (match y [(Ok v) (< u v) _ true])
       (Err u) (match y [(Err v) (< u v) _ false])])))

(impl Display (Result :Display a :Display e)
  (defn show [self]
    (match self
      [(Ok u) (str-concat "Ok(" (str-concat (show u) ")"))
       (Err u) (str-concat "Err(" (str-concat (show u) ")"))])))

(defn is-ok? "Test if a Result is Ok" [r]
  (match r
    [(Ok _) true
     (Err _) false]))

(defn is-err? "Test if a Result is Err" [r]
  (match r
    [(Ok _) false
     (Err _) true]))

(defn unwrap-or "Extract Ok value or return default" [default r]
  (match r
    [(Ok v) v
     (Err _) default]))

(defn map-ok "Apply function to Ok value, pass through Err" [f r]
  (match r
    [(Ok v) (Ok (f v))
     (Err e) (Err e)]))

(defn map-err "Apply function to Err value, pass through Ok" [f r]
  (match r
    [(Ok v) (Ok v)
     (Err e) (Err (f e))]))

(defn and-then "Chain a fallible computation on Ok value" [f r]
  (match r
    [(Ok v) (f v)
     (Err e) (Err e)]))

;; ── Self-tests ───────────────────────────────────────────────────────
;; Backing file `fn/result/test.cl`: exercises the combinators and the
;; trait impls with the in-language harness (`testing.assertions` does not
;; depend on `fn.result`, so there is no load cycle).

(mod- test)
