;; 32-typed-failure.cl -- Carry absence to the response boundary
;;
;; Run after 31's input lesson:
;; Follow README.md's build steps, then from examples/ set:
;;   export CRANELISP_NO_ENV=1 CRANELISP_LIB= CRANELISP_PLATFORM_PATH=../target/debug
;; Then supply the scripted input:
;;   printf '4\nnot-a-number\n0\n' | \
;;     ../target/debug/cranelisp --run 32-typed-failure.cl
;; Stdout, one line each: quotient: 30 / no quotient / no quotient
;; Exit: 3, one per expected response. Closed stdin: exit 2, three
;; "no quotient" lines (read-line returns the empty string at EOF).
;;
;; parse-int returns (Option Int). div-i64 also returns (Option Int).
;; Neither absence is a process fault. Helpers preserve None instead of
;; inventing a zero quotient, which would hide failure as a plausible result.

(platform stdio)
(import [platform.stdio [read-line print]])
(import [primitives [Option None Some parse-int div-i64 bind]])

;; Only divide when parsing succeeded. A zero divisor also yields None.
(defn quotient-from [text]
  (match (parse-int text)
    [None None
     (Some divisor) (div-i64 120 divisor)]))

;; Another helper passes absence on unchanged; it chooses no message.
(defn label-quotient [answer]
  (match answer
    [None None
     (Some q) (Some (str-concat "quotient: " (int-to-string q)))]))

;; This is the response boundary. IO supplies input, the helpers carry an
;; optional answer, and only here do we choose what the user should see.
;; Option deliberately forgets which step failed. An application needing
;; distinct parse/division messages would use a sum type with those cases.
;; Result is one such library type, not a primitive. A free-standing program
;; can define its own sum type using lesson 10's deftype; no stdlib is needed.
(defn respond [expected]
  (bind (read-line)
    (fn [text]
      (let [answer (label-quotient (quotient-from text))
            message (match answer
                      [None "no quotient"
                       (Some label) label])]
        (bind (print message)
          (fn [_] (pure (if (str-eq message expected) 1 0))))))))

(defn main []
  (bind (respond "quotient: 30") (fn [valid]
  (bind (respond "no quotient") (fn [invalid]
  (bind (respond "no quotient") (fn [zero]
    (pure (add-i64 valid (add-i64 invalid zero))))))))))
