;; 30-io-hello.cl -- Testable IO with the test-capture platform
;;
;; Example 29 introduced the IO model (pure, bind, combinators) and used
;; the `stdio` platform to write to the console. This example does NOT
;; re-teach those primitives -- it introduces ONE new idea: a *different
;; platform* that captures `print` output in memory instead of writing it
;; to the terminal.
;;
;; A "platform" supplies the concrete implementation of effectful
;; functions like `print`. The IO model is platform-agnostic: the same
;; `(print ...)` call means "write a string" regardless of where the
;; bytes actually go. Swapping `(platform stdio)` for
;; `(platform test-capture)` redirects every `print` into an in-memory
;; buffer -- which is exactly what you want when running a program under
;; test, where interactive console IO is unavailable or undesirable.
;;
;; 31 returns to stdio with scripted input. Piping known lines makes
;; that lesson runnable without a person at the console.
;;
;; Running: follow README.md's build steps, then from examples/ set:
;;   export CRANELISP_NO_ENV=1 CRANELISP_LIB= CRANELISP_PLATFORM_PATH=../target/debug
;;   ../target/debug/cranelisp --run 30-io-hello.cl

;; Load the test-capture platform DLL instead of stdio. `print` now
;; writes into an in-memory buffer rather than the console.
(platform test-capture)

;; The public IO operations are unchanged -- only the platform differs.
(import [primitives [pure bind]])
(import [platform.test-capture [print]])


;; === Capturing a single effect ===

;; Under test-capture, `print` still has type (Fn [String] (IO Int)) and
;; still returns 0. The difference is purely in *where* the bytes go.
(defn check-captured-hello []
  ;; Captured output: appends "hello, world" to the capture buffer (not the console).
  (print "hello, world"))                            ;; -> 0


;; === Sequencing captured effects ===

;; bind sequences captured prints exactly as it does console prints --
;; the platform swap is invisible to the IO plumbing.
(defn check-captured-sequence []
  ;; Effects: appends "hello," then "world!" to the capture buffer.
  (bind (print "hello,")
    (fn [_] (print "world!"))))                       ;; -> 0


;; === Mixing captured IO with a computed result ===

;; A program can perform captured effects and still thread a pure value
;; out through the IO chain. This is the shape every testable IO program
;; takes: do some effects, then report a checkable result.
(defn check-effect-then-result []
  ;; Captured output: captures "computing...". Result: 99.
  (bind (print "computing...")
    (fn [_] (pure 99))))                              ;; -> 99


;; --- Expected results ---
;;
;; check-captured-hello:     0
;; check-captured-sequence:  0
;; check-effect-then-result: 99
;;
;; Expected exit: 3, one per correct yielded result.
;;
;; Captured output (in execution order, held in memory -- not printed):
;;   hello, world
;;   hello,
;;   world!
;;   computing...

(defn main []
  (bind (check-captured-hello) (fn [r1]
  (bind (check-captured-sequence) (fn [r2]
  (bind (check-effect-then-result) (fn [r3]
    (pure (add-i64 (if (eq-i64 r1 0) 1 0)
            (add-i64 (if (eq-i64 r2 0) 1 0)
                     (if (eq-i64 r3 99) 1 0))))
  )))))))
