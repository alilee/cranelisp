;; 09-strings.cl -- String literals and string operations
;;
;; Strings are Unicode text, managed by reference counting.
;; Counting and indexing use scalar values, not UTF-8 bytes or grapheme clusters.
;; String literals are written in double quotes: "hello"
;;
;; String primitives used here (the `primitives` module exposes more —
;; `split` is taught in 14 after Vec; `trim` and `parse-int` remain untaught):
;;   str-concat    (String -> String -> String)  concatenate two strings
;;   str-eq        (String -> String -> Bool)     string equality
;;   str-len       (String -> Int)                length in Unicode scalar values
;;   int-to-string (Int -> String)                integer to string
;;   float-to-string (Float -> String)            float to string
;;   bool-to-string  (Bool -> String)             boolean to "true"/"false"
;;
;; Since batch programs return Int from main, we use str-len and str-eq
;; to convert string results to integers for verification.

;; Five scalars: a, é, 🦀, e, combining acute accent. The final two may
;; display as one grapheme. UTF-8 encoding takes more than five bytes.
(defn check-literal-len [] (str-len "aé🦀é"))

;; Empty string has length zero
(defn check-empty-len [] (str-len ""))

;; Concatenation produces a new string
(defn check-concat []
  (str-len (str-concat "hello" " world")))

;; Chained concatenation
(defn check-concat-chain []
  (str-len (str-concat (str-concat "a" "b") "c")))

;; String equality: same content
(defn check-eq-same []
  (if (str-eq "abc" "abc") 1 0))

;; String equality: different content
(defn check-eq-diff []
  (if (str-eq "abc" "xyz") 1 0))

;; Convert an integer to a string
(defn check-int-to-string []
  (str-len (int-to-string 42)))

;; Convert a boolean to a string ("true" has length 4)
(defn check-bool-to-string []
  (str-len (bool-to-string true)))

;; Strings in let bindings
(defn check-let-string []
  (let [greeting "hello"
        name     "world"
        msg      (str-concat (str-concat greeting ", ") name)]
    (str-len msg)))

;; Strings passed to and returned from functions
(defn make-greeting [who]
  (str-concat "hello, " who))

(defn check-fn-string []
  (str-len (make-greeting "cranelisp")))

;; Build a string from a number and check its content
(defn check-number-string []
  (if (str-eq (int-to-string 0) "0") 1 0))

(import [primitives [substring replace]])

;; substring takes a START and a LENGTH, in scalars: 1,2 selects é and 🦀.
;; char-at returns a one-scalar String, or "" for an invalid index.
;; Empty replacement text is allowed; an empty search inserts only BETWEEN
;; scalars, as if joining (split s "") with the replacement (14).
(defn check-substring []
  (if (str-eq (substring "aé🦀z" 1 2) "é🦀")
    (if (str-eq (substring "aé🦀z" 3 99) "z")
      (if (str-eq (substring "é🦀" 2 1) "")
        (if (str-eq (substring "é🦀" 0 0) "") 1 0)
        0)
      0)
    0))

(defn check-char-at []
  (if (str-eq (char-at "aé🦀" 2) "🦀")
    (if (str-eq (char-at "é" -1) "")
      (if (str-eq (char-at "é" 1) "") 1 0)
      0)
    0))

(defn check-replace []
  (if (str-eq (replace "é🦀" "" "-") "é-🦀")
    (if (str-eq (replace "" "" "-") "") 1 0)
    0))

;; Expected: 5 + 0 + 11 + 3 + 1 + 0 + 2 + 4 + 12 + 16 + 1 = 55
(defn main []
  ;; Lift the combined result with the built-in function pure, giving main
  ;; an (IO Int) result. The runtime uses the Int's low byte as the exit code.
  (pure
    (if (eq-i64 (add-i64 (check-substring)
                         (add-i64 (check-char-at) (check-replace))) 3)
      (add-i64 (check-literal-len)
        (add-i64 (check-empty-len)
          (add-i64 (check-concat)
            (add-i64 (check-concat-chain)
              (add-i64 (check-eq-same)
                (add-i64 (check-eq-diff)
                  (add-i64 (check-int-to-string)
                    (add-i64 (check-bool-to-string)
                      (add-i64 (check-let-string)
                        (add-i64 (check-fn-string)
                                 (check-number-string)))))))))))
      0)))
