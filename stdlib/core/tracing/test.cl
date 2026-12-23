;; core/tracing/test.cl — self-tests for core.tracing (module core.tracing.test)
;;
;; Separate backing file (extraction-stable per spec §8.2.5). Parent declares
;; `(mod- test)`. The traces are built by hand, so no assertion depends on a
;; real timing.

(import [super [Trace TraceCall trace-call-string format-params trace-show
                trace-show-tree]])
(import [testing.assertions [assert-eq]])
(import [macros [SList SCons SNil]])
(import [primitives [Option String Int]])

(defn- call "A trace node with the given name, parameters, children and nanoseconds"
  [:String n :(SList String) ps :(SList Trace) ch :Int ns] :Trace
  (TraceCall n ps "r" ch ns))

(defn- leaf [] :Trace (call "g" (SCons "1" SNil) SNil 0))

(defn- node [] :Trace
  (call "f" (SCons "1" (SCons "2" SNil)) (SCons (leaf) SNil) 2500000))

;; ── format-params ──────────────────────────────────────────────────────

(defn test-format-params-none [] :(Option String)
  (assert-eq "" (format-params :(SList String) SNil)))

(defn test-format-params-one [] :(Option String)
  (assert-eq "a" (format-params (SCons "a" SNil))))

(defn test-format-params-many [] :(Option String)
  (assert-eq "a b c" (format-params (SCons "a" (SCons "b" (SCons "c" SNil))))))

;; ── trace-call-string ──────────────────────────────────────────────────

(defn test-trace-call-string-with-params [] :(Option String)
  (assert-eq "(f 1 2)" (trace-call-string (node))))

(defn test-trace-call-string-without-params [] :(Option String)
  (assert-eq "(h)" (trace-call-string (call "h" SNil SNil 0))))

;; ── trace-show: whole milliseconds, truncated ──────────────────────────

(defn test-trace-show-renders-result-and-ms [] :(Option String)
  (assert-eq "(f 1 2) => r [2ms]" (trace-show (node))))

(defn test-trace-show-truncates-below-one-ms [] :(Option String)
  (assert-eq "(h) => r [0ms]" (trace-show (call "h" SNil SNil 999999))))

(defn test-trace-show-one-ms [] :(Option String)
  (assert-eq "(h) => r [1ms]" (trace-show (call "h" SNil SNil 1000000))))

;; ── trace-show-tree ────────────────────────────────────────────────────

(defn test-trace-show-tree-skips-root-frame [] :(Option String)
  (assert-eq "(f 1 2) => r [2ms]\n  (g 1) => r [0ms]\n"
             (trace-show-tree (call "::trace::" SNil (SCons (node) SNil) 3000000))))

(defn test-trace-show-tree-shows-non-root-node [] :(Option String)
  (assert-eq "(g 1) => r [0ms]\n" (trace-show-tree (leaf))))
