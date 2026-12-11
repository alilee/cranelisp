;; testing.cl — Test infrastructure group
;;
;; Submodules:
;;   testing.assertions — assert-eq, assert-true, assert-false, check
;;
;; The REPL-only runner is the top-level `test-runner` module, outside this
;; group, so a batch program importing `testing` never compiles a reference
;; to `discover-tests` (REPL spec §16.6).

(import [prelude []])

(mod assertions)
