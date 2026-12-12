;; 38-trace.cl -- A trace is returned data
;;
;; Read after 37. (trace expr) evaluates expr once, strictly and sequentially,
;; and returns Trace rather than expr's original typed value. It prints
;; nothing. We can match the tree, examine strings, or pass it to a formatter.
;; This example needs no standard-library formatter.
;;
;; The synthetic root is ::trace::, with empty parameters, the body's
;; formatted result and the recorded calls as children (spec §4.12.2).
;; Each TraceCall has name, params, result, children and nanos fields.
;; Durations vary, so no check compares a particular elapsed time.

(import [primitives [Trace TraceCall name params result children]])
(import [macros [SCons SNil]])

;; SList, used in 28, is the compiler's linked list type: SNil ends the list, while
;; (SCons head tail) carries an element and the rest. Descend into children
;; for nested calls and into tail for siblings.
(defn count-calls [calls]
  (match calls
    [SNil 0
     (SCons call tail)
       (add-i64 1 (add-i64 (count-calls (children call))
                           (count-calls tail)))]))

(defn identity [x] x)

(defn check-root [tree]
  (if (str-eq (name tree) "::trace::") 1 0))

(defn check-params [tree]
  (match (params tree) [SNil 1 (SCons _ _) 0]))

(defn check-result [tree]
  ;; "7" is String data, not the original Int 7.
  (if (str-eq (result tree) "7") 1 0))

(defn check-child [tree]
  (match (children tree)
    [SNil 0
     (SCons call _)
       (match call
         [(TraceCall _ args value _ _)
           (match args
             [SNil 0
              (SCons first _)
                (if (str-eq first "7")
                  (if (str-eq value "7") 1 0)
                  0)])])]))

;; Expected exit: 5. The identity call has no child calls of its own.
(defn main []
  (let [tree (trace (identity 7))]
    (pure
      (add-i64 (check-root tree)
        (add-i64 (check-params tree)
          (add-i64 (check-result tree)
            (add-i64 (check-child tree)
              (if (eq-i64 (count-calls (children tree)) 1) 1 0))))))))

;; Bounded REPL inspection exercise (paste without these comment prefixes).
;; Start a fresh REPL in a scratch project with examples/lib as its library
;; path. This exercise uses only compiler primitives and special forms.
;;
;; (defn one [:Int x] (add-i64 x 1))
;; /clif one
;; /disasm one
;; Both answer for one's single concrete body: intermediate IR, then native
;; instructions. The instruction spelling depends on the host architecture.
;;
;; (defn f [x] x)
;; (f 7)
;; (f true)
;; /clif f
;; /disasm f
;; These refuse to choose implicitly and list the Int and Bool bodies by type.
;; /clif :(Fn [Int] Int) f
;; /disasm :(Fn [Int] Int) f
;; The qualifier selects the Int body. A qualifier naming no compiled body is
;; refused too; it does not request a new specialisation.
;;
;; (defmacro keep [x] x)
;; /clif keep
;; /disasm keep
;; A macro expands and has no compiled body for either command to show.
;; Inspect a function defined by an expansion by that function's own name.
;; If inspecting a cached module is refused, /mod <module> recompiles it.
