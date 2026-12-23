;; fn/result/test.cl — self-tests for fn.result (module fn.result.test)
;;
;; Separate backing file (extraction-stable per spec §8.2.5). Parent declares
;; `(mod- test)`. Uses the in-language harness (`testing.assertions` does NOT
;; depend on `fn.result`, so no load cycle). `(Ok …)`/`(Err …)` are annotated
;; with the full `(Result Int String)` so the unused partner type var is pinned.

(import [super [Result Ok Err is-ok? is-err? unwrap-or map-ok map-err and-then]])
(import [testing.assertions [assert-true assert-false assert-eq]])
(import [compare.eq [= !=]])
(import [compare.ord [<]])
(import [text.display [show]])
(import [primitives [Option String Int add-i64]])

(defn test-is-ok [] :(Option String)
  (assert-true (is-ok? :(Result Int String) (Ok 1))))

(defn test-is-err [] :(Option String)
  (assert-true (is-err? :(Result Int String) (Err "boom"))))

(defn test-ok-not-err [] :(Option String)
  (assert-false (is-err? :(Result Int String) (Ok 1))))

(defn test-unwrap-or-ok [] :(Option String)
  (assert-eq 5 (unwrap-or 0 :(Result Int String) (Ok 5))))

(defn test-unwrap-or-err [] :(Option String)
  (assert-eq 0 (unwrap-or 0 :(Result Int String) (Err "x"))))

(defn test-map-ok [] :(Option String)
  (let [r :(Result Int String) (Ok 2)]
    (assert-eq 3 (unwrap-or 0 (map-ok (fn [x] (add-i64 x 1)) r)))))

(defn- inc-ok [:Int x] :(Result Int String)
  (Ok (add-i64 x 1)))

(defn test-and-then-ok [] :(Option String)
  (let [r :(Result Int String) (Ok 3)]
    (assert-eq 4 (unwrap-or 0 (and-then inc-ok r)))))

;; ── Trait impls ──────────────────────────────────────────────────────

(defn test-eq-ok [] :(Option String)
  (assert-true (= :(Result Int String) (Ok 1) (Ok 1))))

(defn test-eq-err-payload-differs [] :(Option String)
  (assert-true (!= :(Result Int String) (Err "a") (Err "b"))))

(defn test-eq-ctor-differs [] :(Option String)
  (assert-true (!= :(Result Int Int) (Ok 1) (Err 1))))

(defn test-ord-ok-lt-err [] :(Option String)
  (assert-true (< :(Result Int Int) (Ok 9) (Err 0))))

(defn test-ord-err-not-lt-ok [] :(Option String)
  (assert-false (< :(Result Int Int) (Err 0) (Ok 9))))

(defn test-ord-payload-decides [] :(Option String)
  (assert-true (< :(Result Int Int) (Err 1) (Err 2))))

(defn test-show-ok [] :(Option String)
  (assert-eq "Ok(1)" (show :(Result Int String) (Ok 1))))

(defn test-show-err [] :(Option String)
  (assert-eq "Err(bad)" (show :(Result Int String) (Err "bad"))))
