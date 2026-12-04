;; text/string/test.cl — self-tests for text.string (module text.string.test)
;;
;; Separate backing file (extraction-stable per spec §8.2.5). Parent declares
;; `(mod- test)`. Exercises the string helpers plus the new `char-to-digit`/
;; `digit-to-char` (gap G4) and `replace-at`/`str-assoc` (gap G5). The
;; non-ASCII rows pin scalar-value counting (spec §3.1).

(import [super [str blank? repeat-str index-of reverse-str pad-left pad-right
                char-to-digit digit-to-char replace-at str-assoc]])
(import [testing.assertions [assert-true assert-false assert-eq]])
(import [primitives [Option Some String Vec split join vec-len vec-get]])

(defn test-blank-empty [] :(Option String)
  (assert-true (blank? "")))

(defn test-not-blank [] :(Option String)
  (assert-false (blank? "x")))

(defn test-str-empty [] :(Option String)
  (assert-eq "" (str)))

(defn test-str-values [] :(Option String)
  (assert-eq "n=42" (str "n=" 42)))

(defn test-repeat-str [] :(Option String)
  (assert-eq "aaa" (repeat-str "a" 3)))

(defn test-index-of [] :(Option String)
  (assert-eq 2 (index-of "abcde" "cd")))

(defn test-index-of-absent [] :(Option String)
  (assert-eq -1 (index-of "abc" "z")))

(defn test-index-of-first-of-several [] :(Option String)
  (assert-eq 1 (index-of "abab" "b")))

(defn test-index-of-at-start [] :(Option String)
  (assert-eq 0 (index-of "abc" "ab")))

(defn test-index-of-empty-substr [] :(Option String)
  (assert-eq 0 (index-of "abc" "")))

(defn test-index-of-counts-scalars [] :(Option String)
  (assert-eq 2 (index-of "héllo" "l")))

(defn test-reverse-str [] :(Option String)
  (assert-eq "cba" (reverse-str "abc")))

(defn test-reverse-str-empty [] :(Option String)
  (assert-eq "" (reverse-str "")))

(defn test-reverse-str-keeps-scalars-whole [] :(Option String)
  (assert-eq "olléh" (reverse-str "héllo")))

(defn test-pad-left [] :(Option String)
  (assert-eq "..ab" (pad-left "ab" 4 ".")))

(defn test-pad-right-counts-scalars [] :(Option String)
  (assert-eq "é.." (pad-right "é" 3 ".")))

;; char-to-digit / digit-to-char — G4
(defn test-char-to-digit [] :(Option String)
  (assert-eq 7 (char-to-digit "7")))

(defn test-char-to-digit-non-digit [] :(Option String)
  (assert-eq -1 (char-to-digit "x")))

(defn test-char-to-digit-multichar [] :(Option String)
  (assert-eq -1 (char-to-digit "12")))

(defn test-digit-to-char [] :(Option String)
  (assert-eq "3" (digit-to-char 3)))

(defn test-digit-to-char-out-of-range [] :(Option String)
  (assert-eq "" (digit-to-char 10)))

(defn test-digit-to-char-last [] :(Option String)
  (assert-eq "9" (digit-to-char 9)))

(defn test-digit-to-char-negative [] :(Option String)
  (assert-eq "" (digit-to-char -1)))

(defn test-char-digit-roundtrip [] :(Option String)
  (assert-eq 5 (char-to-digit (digit-to-char 5))))

;; replace-at / str-assoc — G5
(defn test-replace-at [] :(Option String)
  (assert-eq "aXc" (replace-at "abc" 1 "X")))

(defn test-replace-at-first [] :(Option String)
  (assert-eq "Xbc" (replace-at "abc" 0 "X")))

(defn test-replace-at-last [] :(Option String)
  (assert-eq "abX" (replace-at "abc" 2 "X")))

(defn test-replace-at-out-of-range [] :(Option String)
  (assert-eq "abc" (replace-at "abc" 9 "X")))

(defn test-replace-at-counts-scalars [] :(Option String)
  (assert-eq "hélXo" (replace-at "héllo" 3 "X")))

(defn test-str-assoc-alias [] :(Option String)
  (assert-eq "aXc" (str-assoc "abc" 1 "X")))

;; split / join — language-level guards. These deliberately use only
;; the public primitives and ordinary Vec access. The Rust runtime boundary is
;; an implementation detail and is not reproduced in stdlib.
(defn test-split-nonempty [] :(Option String)
  (assert-eq 3 (vec-len (split "a,b,c" ","))))

(defn test-split-empty-input [] :(Option String)
  (assert-eq (Some "") (vec-get (split "" ",") 0)))

(defn test-split-multichar-delimiter [] :(Option String)
  (assert-eq (Some "b") (vec-get (split "a::b::c" "::") 1)))

(defn test-join-empty-vec [] :(Option String)
  (assert-eq "" (join "," :(Vec String) [])))

(defn test-split-join-roundtrip [] :(Option String)
  (assert-eq "one::two::three" (join "::" (split "one::two::three" "::"))))

;; The element and joined result escape their construction expressions. These
;; are the user-observable lifetime faces of R-3: no source String, separator,
;; or intermediate Vec remains available to prop up the returned String.
(defn test-split-element-has-independent-lifetime [] :(Option String)
  (assert-eq (Some "right") (vec-get (split "left=right" "=") 1)))

(defn test-join-result-has-independent-lifetime [] :(Option String)
  (assert-eq "left=right" (join "=" ["left" "right"])))
