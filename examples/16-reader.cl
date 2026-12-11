;; Reading forms -- punctuation changes meaning before type checking
;;
;; Commas separate tokens exactly like spaces. String escapes instead put
;; characters inside a value: \n newline, \t tab, \" quote, \\ backslash.
;; Neither comma nor semicolon inside a string is source punctuation.
;; The length here counts Unicode scalars, including each escaped character.

(defn check-escapes []
  (if (eq-i64 (str-len "\n\t\"\\") 4) 1 0))

(defn check-commas []
  (if (eq-i64 (add-i64 20, 22) 42) 1 0))

;; A quoted form is syntax data, not the value of evaluating that form.
;; '42 is an SexpInt; '(add-i64 20 22) is an SexpList, not Int 42.
;; The macros module supplies the syntax constructors. Import the constructor
;; you inspect just as with an ordinary ADT. Later macros transform this data.
(import [macros [SexpInt SexpList]])

(defn check-quoted-int []
  (match '42 [(SexpInt n) (if (eq-i64 n 42) 1 0) _ 0]))

(defn check-quoted-call []
  (match '(add-i64 20 22) [(SexpList _) 1 _ 0]))

;; Use explicit fn for anonymous functions. The reader recognises #(...),
;; but the delivered compiler does not yet implement its shorthand expansion.
;; Quoting is not a way to execute a call later: invoke a closure for that.
(defn check-closure []
  (let [later (fn [] (add-i64 20 22))]
    (if (eq-i64 (later) 42) 1 0)))

;; Expected exit: 5.
(defn main []
  (pure
    (add-i64 (check-escapes)
      (add-i64 (check-commas)
        (add-i64 (check-quoted-int)
          (add-i64 (check-quoted-call) (check-closure)))))))
