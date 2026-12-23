;; text/string.cl — String operations and str macro
;;
;; Higher-level string functions built on the string primitives
;; (`substring`, `char-at`, `split`, `join`, `str-len`, `str-concat`, …),
;; which this module imports from `primitives` like any other module.
;;
;; Lengths, indices and widths count Unicode scalar values, as the primitives
;; do (spec §3.1).
;;
;; Also provides the `str` macro for concatenating string representations.
;;
;; Spec: plan-stdlib.md §3.3

(import [prelude []])
(import [primitives [*]])
(import [collections.vec [vec-reverse]])
;; `str` shows each argument; its template's `show` is read here (spec §9.8).
(import [text.display [show]])

;; Macro bodies use qualified macros/ names so expansion results are
;; independent of the call-site's imports (spec §9.1.3).
(defmacro str "Concatenate string representations of all arguments"
  ([] (macros/SexpStr ""))
  ([x] `(show ~x))
  ([x &rest] `(primitives/str-concat (show ~x) (str ~@rest))))

(defn blank? "Test if a string is empty or contains only whitespace"
  [:String s] :Bool
  (str-eq (trim s) ""))

(defn repeat-str "Repeat a string n times"
  [:String s :Int n] :String
  (if (le-i64 n 0) ""
    (str-concat s (repeat-str s (sub-i64 n 1)))))

;; `index-of` keeps its -1 not-found result: it is this function's own
;; contract, not a mapped failure. The empty substring occurs at 0. Otherwise
;; the text before the first occurrence is the first piece of a split, which
;; a non-empty separator always yields.
(defn index-of "Scalar-value index of the first occurrence of substr, or -1 if not found"
  [:String s :String substr] :Int
  (if (str-eq substr "") 0
    (if (contains? s substr)
      (match (vec-get (split s substr) 0)
        [(Some before) (str-len before)
         None          -1])
      -1)))

(defn reverse-str "Reverse a string by Unicode scalar value"
  [:String s] :String
  (join "" (vec-reverse (split s ""))))

(defn pad-left "Pad a string on the left to the given width with the pad character"
  [:String s :Int width :String pad] :String
  (let [len (str-len s)]
    (if (ge-i64 len width) s
      (str-concat (repeat-str pad (sub-i64 width len)) s))))

(defn pad-right "Pad a string on the right to the given width with the pad character"
  [:String s :Int width :String pad] :String
  (let [len (str-len s)]
    (if (ge-i64 len width) s
      (str-concat s (repeat-str pad (sub-i64 width len))))))

;; ── char<->digit ─────────────────────────────────────────────────────
;; `char-to-digit` maps a single-character decimal-digit string to its Int
;; value, returning the sentinel -1 for any non-digit (so callers branch on
;; `(< d 0)` rather than crash). `digit-to-char` is the inverse for 0..9.
;; Both are direct compositions over the digit table "0123456789" — no new
;; primitive.
;;
;; The names keep the `-to-` spelling although names containing `->` now
;; parse: renaming would break callers, including the exemplar
;; (plan-stdlib.md §3.3).

(defn char-to-digit "Decimal digit char 0-9 to its Int value, or -1 if not a digit"
  [:String ch] :Int
  (if (eq-i64 (str-len ch) 1)
    (index-of "0123456789" ch)
    -1))

(defn digit-to-char "Int 0-9 to its single-character string, or empty if out of range"
  [:Int d] :String
  (if (lt-i64 d 0) ""
    (if (gt-i64 d 9) ""
      (char-at "0123456789" d))))

;; ── replace-at / str-assoc ───────────────────────────────────────────
;; Functional string-index set: return `s` with the scalar value at `idx`
;; replaced by `ch` (a single-scalar string). Composed from
;; `substring`/`str-concat`. `str-assoc` is the Clojure-aligned alias
;; (matching collections `assoc`'s "set at key" shape). Out-of-range `idx`
;; returns `s` unchanged.

(defn replace-at "Return s with the character at idx replaced by ch (single char)"
  [:String s :Int idx :String ch] :String
  (let [len (str-len s)]
    (if (lt-i64 idx 0) s
      (if (ge-i64 idx len) s
        (str-concat (substring s 0 idx)
          (str-concat ch (substring s (add-i64 idx 1) (sub-i64 len (add-i64 idx 1)))))))))

(defn str-assoc "Clojure-aligned alias for replace-at: set the char at idx"
  [:String s :Int idx :String ch] :String
  (replace-at s idx ch))

;; ── Self-tests ───────────────────────────────────────────────────────
;; Backing file `text/string/test.cl` (module `text.string.test`).

(mod- test)
