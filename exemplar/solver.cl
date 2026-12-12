;; solver.cl — Sudoku constraint propagation and backtracking solver
;;
;; Implements:
;; - eliminate: remove a digit from a cell's candidates
;; - propagate: iterate constraint elimination to fixpoint
;; - find-min-candidates: MRV heuristic for backtracking
;; - solve: main solver combining propagation and backtracking
;;
;; The solver uses only Int and Vec operations; strings appear only in the board
;; formatters. No result type here contains `IO`, and the module declares no
;; platform, since only an entry may declare one (spec/10-io.md §10.9.1).

(import [collections.vec [get range vec-map vec-reduce]])
(import [primitives [char-at str-concat not]])
(import [text.string [digit-to-char char-to-digit]])
(import [testing.assertions [check assert-eq assert-false]])

(import [grid [Grid Given Solved Candidates Success Unsolvable
               full-mask bit-set? bit-clear bit-count bit-lowest
               cell-at set-cell peers is-solved cell-value make-grid
               walk-step Visit WalkEnd WrongSize]])

;; ── Constraint Propagation ─────────────────────────────────────────────

;; Eliminate digit d from the candidates of cell at index idx.
;; Returns (Some grid) on success. Returns None when the grid has no consistent
;; elimination: a contradiction, or an `idx` outside the grid, which no peer
;; index is but which must not pass as an elimination that changed nothing.
;;
;; If the cell is Given or Solved, no change needed.
;; If it's Candidates:
;;   - Clear the digit from the bitmask
;;   - If bitmask becomes 0: contradiction (no candidates left)
;;   - If bitmask has exactly 1 bit: cell is determined -> Solved
;;   - Otherwise: cell still has multiple candidates
(defn eliminate [g idx d]
  (match (cell-at g idx)
    [None None
     (Some cell)
       (match cell
         [(Given v)  (if (= v d) None (Some g))
          (Solved v) (if (= v d) None (Some g))
          (Candidates mask)
            (if (not (bit-set? mask d))
              ;; Digit not in candidates, no change
              (Some g)
              (let [new-mask (bit-clear mask d)]
                (if (= new-mask 0)
                  ;; Contradiction: no candidates left
                  None
                  (if (= (bit-count new-mask) 1)
                    ;; Determined: exactly one candidate remains
                    (set-cell g idx (Solved (bit-lowest new-mask)))
                    ;; Reduced: still multiple candidates
                    (set-cell g idx (Candidates new-mask))))))])]))

;; Eliminate a digit from all peers of a given cell.
;; Used when a cell becomes determined (Given or Solved with value d).
;; Returns (Some grid) on success, None if any elimination causes contradiction.
;; `get`'s `None` marks the end of the peer list.
(defn eliminate-from-peers-helper [g peer-list d i]
  (match (get peer-list i)
    [None (Some g)
     (Some peer-idx)
       (match (eliminate g peer-idx d)
         [None None
          (Some g2) (eliminate-from-peers-helper g2 peer-list d (+ i 1))])]))

(defn eliminate-from-peers [g idx d]
  (eliminate-from-peers-helper g (peers idx) d 0))

;; Single pass of constraint propagation:
;; For every determined cell (Given or Solved), eliminate its value
;; from all peers' candidates.
;;
;; Returns (Some grid) with propagated constraints, or None on contradiction
;; or when the grid does not hold 81 cells.
(defn propagate-pass-helper [g i]
  (match (walk-step g i)
    [WalkEnd (Some g)
     WrongSize None
     (Visit cell)
       (match cell
         [(Given v)
            (match (eliminate-from-peers g i v)
              [None None
               (Some g2) (propagate-pass-helper g2 (+ i 1))])
          (Solved v)
            (match (eliminate-from-peers g i v)
              [None None
               (Some g2) (propagate-pass-helper g2 (+ i 1))])
          (Candidates _)
            (propagate-pass-helper g (+ i 1))])]))

;; Whether two cells differ: in kind, or as candidate sets in their masks.
(defn cells-differ [c1 c2]
  (match c1
    [(Candidates m1)
       (match c2
         [(Candidates m2) (!= m1 m2)
          _ true])
     (Given _)
       (match c2
         [(Given _) false
          _ true])
     (Solved _)
       (match c2
         [(Solved _) false
          _ true])]))

;; Check if any cell was changed during propagation, comparing cell by
;; cell with `cells-differ`. Returns true if grids differ, including in size.
(defn grids-differ-helper [g1 g2 i]
  (match (cell-at g1 i)
    [None
       (match (cell-at g2 i)
         [None false
          _ true])
     (Some c1)
       (match (cell-at g2 i)
         [None true
          (Some c2)
            (if (cells-differ c1 c2) true
              (grids-differ-helper g1 g2 (+ i 1)))])]))

;; Propagate constraints to fixpoint.
;; Repeatedly applies propagate-pass until no changes occur or contradiction.
(defn propagate [g]
  (match (propagate-pass-helper g 0)
    [None None
     (Some g2)
       (if (grids-differ-helper g g2 0)
         ;; Something changed, keep propagating
         (propagate g2)
         ;; No change, fixpoint reached
         (Some g2))]))

;; ── MRV Heuristic ──────────────────────────────────────────────────────

;; Find the index of the unfixed cell with the fewest candidates.
;; This is the Minimum Remaining Values (MRV) heuristic.
;; Returns (Some idx), or None when no cell can be guessed: every cell is
;; determined, or the grid does not hold 81 cells.
(defn find-min-helper [g i best-idx best-count]
  (match (walk-step g i)
    [WalkEnd (if (= best-idx -1) None (Some best-idx))
     WrongSize None
     (Visit cell)
       (match cell
         [(Candidates mask)
            (let [cnt (bit-count mask)]
              (if (if (= best-idx -1) true (< cnt best-count))
                (find-min-helper g (+ i 1) i cnt)
                (find-min-helper g (+ i 1) best-idx best-count)))
          (Given _) (find-min-helper g (+ i 1) best-idx best-count)
          (Solved _) (find-min-helper g (+ i 1) best-idx best-count)])]))

(defn find-min-candidates [g]
  (find-min-helper g 0 -1 10))

;; ── Backtracking Search ───────────────────────────────────────────────

;; Try the candidate digits of `mask` at `idx` of `g` in ascending order from
;; `d`, and return the first solution, or `Unsolvable` when no digit solves.
;; Stopping at the first solution keeps the cost of a puzzle with many
;; solutions to that of finding one.
(defn guess [g idx mask d]
  (if (> d 9) Unsolvable
    (if (not (bit-set? mask d))
      (guess g idx mask (+ d 1))
      (match (match (set-cell g idx (Solved d))
               [None Unsolvable
                (Some g2) (solve g2)])
        [(Success solution) (Success solution)
         Unsolvable (guess g idx mask (+ d 1))]))))

;; Main solver: propagate, then backtrack if needed.
;;
;; Algorithm:
;; 1. Propagate constraints
;; 2. If contradiction, or the grid does not hold 81 cells -> Unsolvable
;; 3. If all cells determined -> Success
;; 4. Otherwise: pick cell with fewest candidates (MRV),
;;    and try its candidates in order until one solves (`guess`)
(defn solve [g]
  (match (propagate g)
    [None Unsolvable
     (Some g2)
       (if (is-solved g2)
         (Success g2)
         ;; Need to guess: find cell with minimum candidates
         (match (find-min-candidates g2)
           [None Unsolvable
            (Some idx)
              (match (cell-at g2 idx)
                [None Unsolvable
                 (Some cell)
                   (match cell
                     [(Candidates mask) (guess g2 idx mask 1)
                      _ Unsolvable])])]))]))

;; ── Board Formatting ──────────────────────────────────────────────────
;;
;; A board prints one row per line, with a rule between the 3×3 boxes:
;;   d d d | d d d | d d d
;;   ...
;;   ------+-------+------

;; The text to put before column or row `i`: none before the first, `boundary`
;; before the fourth and seventh, `plain` otherwise.
(defn board-separator [i plain boundary]
  (if (= i 0) ""
    (if (if (= i 3) true (= i 6)) boundary plain)))

(defn column-separator [col] (board-separator col " " " | "))

(defn row-separator [row] (board-separator row "\n" "\n------+-------+------\n"))

;; Convert a cell value (1-9) to its string digit, or "." for 0.
(defn digit-string [v]
  (if (= v 0) "." (digit-to-char v)))

;; The digit of the cell at `i` of `g`, "." when undetermined, or "?" when `i`
;; is outside the grid.
(defn cell-digit [g i]
  (match (cell-at g i)
    [(Some c) (digit-string (cell-value c))
     None "?"]))

;; One puzzle-string character for display: `0` shows as `.`.
(defn format-cell-char [s i]
  (let [ch (char-at s i)]
    (if (= ch "0") "." ch)))

;; Lay out `(cell-text idx)` for the 81 indices as a board.
(defn format-board-with [cell-text]
  (vec-reduce
    (fn [board row]
      (str-concat board
        (str-concat (row-separator row)
          (vec-reduce
            (fn [line col]
              (str-concat line
                (str-concat (column-separator col) (cell-text (+ (* row 9) col)))))
            ""
            (range 0 9)))))
    ""
    (range 0 9)))

;; Format an 81-character puzzle string as a board.
(defn format-board-str [s]
  (format-board-with (fn [i] (format-cell-char s i))))

;; Format a Grid as a board; an undetermined cell shows as `.`.
(defn format-board [g]
  (format-board-with (fn [i] (cell-digit g i))))

;; ── Tests ───────────────────────────────────────────────────────────────
;;
;; Each `test-*` returns `(Option String)`, `None` for a pass
;; (repl/spec/16-test-discovery.md §16.1). `tests.cl` calls them, and
;; `cranelisp --test` discovers them.

;; --- Elimination tests ---

;; Cell 0 holds `mask` as Candidates; the rest are Given 1.
(defn make-test-grid-with-mask [mask]
  (Grid (vec-map (fn [i] (if (= i 0) (Candidates mask) (Given 1))) (range 0 81))))

;; Eliminate `d` at `idx` of the test grid whose cell 0 holds `mask`, and show
;; the resulting cell, or "no elimination" when `eliminate` returns `None`.
(defn eliminated-cell [mask idx d]
  (match (eliminate (make-test-grid-with-mask mask) idx d)
    [None "no elimination"
     (Some g)
       (match (cell-at g idx)
         [(Some c) (show c)
          None "outside"])]))

(defn test-eliminate-removes-digit []
  (assert-eq "Candidates 495" (eliminated-cell (full-mask) 0 5)))

(defn test-eliminate-no-effect-on-given []
  (assert-eq "Given 1" (eliminated-cell (full-mask) 1 5)))

;; {3, 7} is the mask 4 + 64 = 68.
(defn test-eliminate-determines-cell []
  (assert-eq "Solved 3" (eliminated-cell 68 0 7)))

;; Removing the last candidate is a contradiction ({5} is the mask 16), and an
;; index outside the grid is a failure, not an elimination that changed nothing.
(defn test-eliminate-fails []
  (check
    (assert-eq "no elimination" (eliminated-cell 16 0 5))
    (assert-eq "no elimination" (eliminated-cell (full-mask) 81 5))
    (assert-eq "no elimination" (eliminated-cell (full-mask) -1 5))))

;; --- Solver tests ---
;;
;; `eliminate` returns `None` when a Given or Solved cell already holds the
;; eliminated digit, so two peers never hold the same value. The compiler's
;; regression guard for that contract is self-contained:
;; `tests/exemplar.rs::t_s2_1_eliminate_contract_on_given_returns_none`.

;; Flatten a solved grid to its bare 81-digit string (no separators).
(defn solution-digits [g]
  (vec-reduce
    (fn [acc i] (str-concat acc (cell-digit g i)))
    ""
    (range 0 81)))

;; Solve `puzzle` and return its 81 solution digits, or why it was not solved.
(defn solve-to-digits [puzzle]
  (match (make-grid puzzle)
    [None "make-grid rejected the puzzle"
     (Some g)
       (match (solve g)
         [(Success solution) (solution-digits solution)
          Unsolvable "unsolvable"])]))

;; The solution of the puzzle `user.cl` and `smoke.cl` print.
(defn easy-solution []
  "483921657967345821251876493548132976729564138136798245372689514814253769695417382")

;; Propagation alone solves this puzzle.
(defn test-easy-puzzle []
  (assert-eq
    (easy-solution)
    (solve-to-digits
      "003020600900305001001806400008102900700000008006708200002609500800203009005010300")))

;; --- Search ---
;;
;; `test-solve-search-puzzle` pins the solution of a puzzle that propagation
;; alone does not solve, so `guess` runs.

;; Propagation stalls on this puzzle.
(defn search-puzzle []
  "2...8.3...6..7..84.3.5..2.9...1.54.8.........4.27.6...3.1..7.4.72..4..6...4.1...3")

(defn test-search-puzzle-needs-search []
  (match (make-grid (search-puzzle))
    [None (Some "make-grid should accept the search puzzle")
     (Some g)
       (match (propagate g)
         [None (Some "propagation should not contradict the search puzzle")
          (Some g2) (assert-false (is-solved g2))])]))

(defn test-solve-search-puzzle []
  (assert-eq
    "245981376169273584837564219976125438513498627482736951391657842728349165654812793"
    (solve-to-digits (search-puzzle))))

(defn test-hard-puzzle []
  (assert-eq
    "812753649943682175675491283154237896369845721287169534521974368438526917796318452"
    (solve-to-digits
      "800000000003600000070090200050007000000045700000100030001000068008500010090000400")))

;; The first `n` cells of the easy solution, as givens.
(defn solution-grid [n]
  (Grid (vec-map (fn [i] (Given (char-to-digit (char-at (easy-solution) i))))
                 (range 0 n))))

(defn solve-outcome [g]
  (match (solve g)
    [(Success _) "solved"
     Unsolvable "unsolvable"]))

;; Two 5s in row 0 is a contradiction. A grid missing cells has no solution
;; either, although every cell it holds is determined.
(defn test-unsolvable []
  (check
    (assert-eq "unsolvable"
      (solve-to-digits
        "550000000000000000000000000000000000000000000000000000000000000000000000000000000"))
    (assert-eq "solved" (solve-outcome (solution-grid 81)))
    (assert-eq "unsolvable" (solve-outcome (solution-grid 80)))
    (assert-eq "unsolvable" (solve-outcome (solution-grid 0)))))

;; --- Puzzles with many solutions ---
;;
;; The web route accepts any 81-cell grid, so `solve` must answer a puzzle
;; with many solutions as promptly as one with a single solution.

;; Whether every given of `puzzle` (a digit, not `.`) is the same digit in
;; the 81-digit `digits`.
(defn keeps-givens [puzzle digits]
  (vec-reduce
    (fn [kept i]
      (if kept
        (let [given (char-at puzzle i)]
          (if (= given ".") true (= given (char-at digits i))))
        false))
    true
    (range 0 81)))

;; "solved" when `puzzle` solves to a grid in which every cell is determined,
;; that keeps its givens and in which no two peers hold the same digit;
;; otherwise why not. Propagation succeeds on a grid with undetermined cells,
;; and a blank puzzle keeps its givens vacuously, so neither check alone shows
;; a solution.
(defn many-solutions-outcome [puzzle]
  (match (make-grid puzzle)
    [None "make-grid rejected the puzzle"
     (Some g)
       (match (solve g)
         [Unsolvable "unsolvable"
          (Success solution)
            (if (not (is-solved solution))
              "a cell is undetermined"
              (if (not (keeps-givens puzzle (solution-digits solution)))
                "a given changed"
                (match (propagate solution)
                  [None "two peers hold the same digit"
                   (Some _) "solved"])))])]))

;; A blank grid, and the easy solution's first four rows with the rest blank
;; (36 givens), each have far more solutions than a search could visit.
(defn test-solve-many-solutions []
  (check
    (assert-eq "solved"
      (many-solutions-outcome
        "................................................................................."))
    (assert-eq "solved"
      (many-solutions-outcome
        "483921657967345821251876493548132976............................................."))))
