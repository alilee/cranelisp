;; tests.cl — the exemplar's test runner. It calls each module's `test-*`
;; function and exits with the number that pass (`score`: `None` → 1,
;; `(Some why)` → 0). A green run exits 46, in the default parallel mode and
;; under `CRANELISP_NO_LENIENT=1`; agreement between the two is the
;; parallel ≡ serial guard (`solver/test-solve-parallel-equiv`).
;;
;; `solver/test-hard-puzzle` is not called: it passes, but a warm serial run
;; solves it in about 22 s after startup, against under 0.1 s for
;; `solver/test-easy-puzzle` (2026-12-03; exemplar/plan-exemplar.md,
;; "Copy-per-guess performance").

(import [collections.vec [vec-reduce]])
(import [grid [test-full-mask test-pow2 test-bit-set? test-bit-clear
               test-bit-count test-bit-lowest test-row-of test-col-of
               test-box-of test-peers-count test-make-grid-wrong-length
               test-parse-cell
               test-cell-at test-is-solved-needs-81-determined
               test-is-solved-with-candidates test-set-cell]])
(import [solver [test-eliminate-removes-digit test-eliminate-no-effect-on-given
                 test-eliminate-determines-cell test-eliminate-fails
                 test-easy-puzzle test-unsolvable test-equiv-puzzle-needs-search
                 test-solve-parallel-equiv]])
(import [html [test-form-page-has-inputs test-form-page-has-action
               test-form-page-has-table test-wrap-tag test-td
               test-error-page-has-message test-error-page-has-link
               test-not-found-page-has-path test-not-found-page-escapes-path
               test-not-found-page-has-link
               test-solution-page-has-digits test-solution-page-given-class
               test-solution-page-mixed]])
(import [form [test-parse-simple test-empty-values-produce-dots
               test-result-length test-url-decode test-field-index-valid
               test-field-index-invalid test-last-position
               test-multiple-digits test-malformed-body]])

;; Map a test outcome to a pass count: None (pass) => 1, (Some _) (fail) => 0.
(defn score [outcome]
  (match outcome
    [None 1
     (Some _) 0]))

(defn main []
  (pure
    (vec-reduce (fn [passed test] (+ passed (score (test))))
      0
      [test-full-mask test-pow2 test-bit-set? test-bit-clear test-bit-count
       test-bit-lowest test-row-of test-col-of test-box-of test-peers-count
       test-make-grid-wrong-length test-parse-cell test-cell-at
       test-is-solved-needs-81-determined test-is-solved-with-candidates
       test-set-cell
       test-eliminate-removes-digit test-eliminate-no-effect-on-given
       test-eliminate-determines-cell test-eliminate-fails test-easy-puzzle
       test-unsolvable test-equiv-puzzle-needs-search test-solve-parallel-equiv
       test-form-page-has-inputs test-form-page-has-action
       test-form-page-has-table test-wrap-tag test-td
       test-error-page-has-message test-error-page-has-link
       test-not-found-page-has-path test-not-found-page-escapes-path
       test-not-found-page-has-link test-solution-page-has-digits
       test-solution-page-given-class test-solution-page-mixed
       test-parse-simple test-empty-values-produce-dots test-result-length
       test-url-decode test-field-index-valid test-field-index-invalid
       test-last-position test-multiple-digits test-malformed-body])))
