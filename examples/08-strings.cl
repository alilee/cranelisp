;; 08-strings.cl -- String literals and string operations
;;
;; Strings are Unicode text, managed by reference counting.
;; Counting and indexing use scalar values, not UTF-8 bytes or grapheme clusters.
;; String literals are written in double quotes: "hello"
;;
;; String primitives used here (the `primitives` module exposes more —
;; `split` is taught in 18 after Vec; `parse-int` follows in 32; trim remains untaught):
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

;; Expected exit: 14, one per correct worked result.
(defn main []
  (pure
    (add-i64 (add-i64 (add-i64 (if (eq-i64 (check-literal-len) 5) 1 0)
          (add-i64 (if (eq-i64 (check-empty-len) 0) 1 0)
            (if (eq-i64 (check-concat) 11) 1 0)))
        (add-i64 (add-i64 (if (eq-i64 (check-concat-chain) 3) 1 0)
            (if (eq-i64 (check-eq-same) 1) 1 0))
          (add-i64 (if (eq-i64 (check-eq-diff) 0) 1 0)
            (if (eq-i64 (check-int-to-string) 2) 1 0))))
      (add-i64 (add-i64 (if (eq-i64 (check-bool-to-string) 4) 1 0)
          (add-i64 (if (eq-i64 (check-let-string) 12) 1 0)
            (if (eq-i64 (check-fn-string) 16) 1 0)))
        (add-i64 (add-i64 (if (eq-i64 (check-number-string) 1) 1 0)
            (if (eq-i64 (check-substring) 1) 1 0))
          (add-i64 (if (eq-i64 (check-char-at) 1) 1 0)
            (if (eq-i64 (check-replace) 1) 1 0)))))))
