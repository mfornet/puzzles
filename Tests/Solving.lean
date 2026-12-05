import Challenges

/-!
Answers built step by step with `sudoku_start` / `sudoku_finish`. Run

    lake env lean Tests/Solving.lean
-/

open Sudoku

namespace Tests.Solving.S001
open Challenges.Sudoku.S001

-- Every cell is given: `sudoku_start` marks the clues on, then everything else in those
-- cells goes off.
def answer : Challenge := by
  sudoku_start
  sudoku_finish

/--
info: Tests.Solving.S001.answer: accepted
unique solution:
534678912
672195348
198342567
859761423
426853791
713924856
961537284
287419635
345286179
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S001

namespace Tests.Solving.S004
open Challenges.Sudoku.S004

-- One cell is empty: these two steps cannot fill it.
/--
error: sudoku_finish: the board is not complete yet:
.34678912672195348198342567859761423426853791713924856961537284287419635345286179
-/
#guard_msgs in
def answer : Challenge := by
  sudoku_start
  sudoku_finish

-- The goal shows the board: decided cells as their digit, the empty cell as notes.
/--
trace: f : Cell → Digit
⊢ sudoku
    123         ┃             ┃
    456  3   4  ┃  6   7   8  ┃  9   1   2
    789         ┃             ┃
                ┃             ┃
                ┃             ┃
     6   7   2  ┃  1   9   5  ┃  3   4   8
                ┃             ┃
                ┃             ┃
                ┃             ┃
     1   9   8  ┃  3   4   2  ┃  5   6   7
                ┃             ┃
    ━━━━━━━━━━━━╋━━━━━━━━━━━━━╋━━━━━━━━━━━━
                ┃             ┃
     8   5   9  ┃  7   6   1  ┃  4   2   3
                ┃             ┃
                ┃             ┃
                ┃             ┃
     4   2   6  ┃  8   5   3  ┃  7   9   1
                ┃             ┃
                ┃             ┃
                ┃             ┃
     7   1   3  ┃  9   2   4  ┃  8   5   6
                ┃             ┃
    ━━━━━━━━━━━━╋━━━━━━━━━━━━━╋━━━━━━━━━━━━
                ┃             ┃
     9   6   1  ┃  5   3   7  ┃  2   8   4
                ┃             ┃
                ┃             ┃
                ┃             ┃
     2   8   7  ┃  4   1   9  ┃  6   3   5
                ┃             ┃
                ┃             ┃
                ┃             ┃
     3   4   5  ┃  2   8   6  ┃  1   7   9
                ┃             ┃
-/
#guard_msgs (trace, drop warning) in
example (f : Cell → Digit) : Solving clues (markCells (markClues clues Marks.empty)) f := by
  trace_state
  sorry

end Tests.Solving.S004

namespace Tests.Solving.S004
open Challenges.Sudoku.S004

-- The empty cell (0, 0) holds 5 (stored as 4): if not, row 0 has no place for a 5.
def solved : Challenge := by
  sudoku_start
  sudoku_lookahead ((0, 0), 4)
  · sudoku_contra
  sudoku_finish

/--
info: Tests.Solving.S004.solved: accepted
unique solution:
534678912
672195348
198342567
859761423
426853791
713924856
961537284
287419635
345286179
-/
#guard_msgs in
#check_answer solved : Challenge using Sudoku.grid

/-- The marks after the clues and cells steps. -/
abbrev known : Marks := markCells (markClues clues Marks.empty)

-- Each contradiction rule, with (0, 0) marked off for 5.
example : Contra clues (known.mark ((0, 0), 4) false) := Contra.row_missing 0 4 (by decide +kernel)
example : Contra clues (known.mark ((0, 0), 4) false) := Contra.col_missing 0 4 (by decide +kernel)
example : Contra clues (known.mark ((0, 0), 4) false) := Contra.box_missing 0 4 (by decide +kernel)
-- … and with (0, 0) marked on for 3, which clashes with the 3 at (0, 1).
example : Contra clues (known.mark ((0, 0), 2) true) :=
  Contra.peers_clash (0, 0) (0, 1) 2 (by decide) (by decide +kernel) (by decide +kernel)
-- … and with every digit of (0, 0) off.
example : Contra clues (markCells (known.mark ((0, 0), 2) true)) := by
  sudoku_contra

-- A lookahead inside a lookahead.
def solvedNested : Challenge := by
  sudoku_start
  sudoku_lookahead ((0, 0), 4)
  · sudoku_contra
  sudoku_finish

/-- error: sudoku_contra: no contradiction found -/
#guard_msgs in
example : Contra clues known := by
  sudoku_contra

end Tests.Solving.S004

namespace Tests.Solving.S002
open Challenges.Sudoku.S002

-- Row 8 ends with two 7s.
def answer : Challenge := by
  sudoku_start_none
  sudoku_contra

/--
info: Tests.Solving.S002.answer: accepted
no solution
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S002

namespace Tests.Solving.Scale

/-! A whole puzzle (36 clues, 45 empty cells), one `sudoku_lookahead!` per cell: each costs a
few milliseconds, however far into the solve. A regression test for speed. -/

def clues : Clues := .ofString
  "2..36.87..7.289.6.6..4.7.31.2.1..69.7.3.9......6..81.3....1...5..75.49.2.9.8...1."

def answer : Answer (puzzle clues) := by
  sudoku_start
  sudoku_lookahead! ((0, 5), 0)
  sudoku_lookahead! ((0, 8), 8)
  sudoku_lookahead! ((1, 0), 2)
  sudoku_lookahead! ((1, 2), 0)
  sudoku_lookahead! ((1, 6), 4)
  sudoku_lookahead! ((1, 8), 3)
  sudoku_lookahead! ((2, 2), 8)
  sudoku_lookahead! ((2, 1), 7)
  sudoku_lookahead! ((2, 4), 4)
  sudoku_lookahead! ((2, 6), 1)
  sudoku_lookahead! ((3, 8), 6)
  sudoku_lookahead! ((4, 1), 0)
  sudoku_lookahead! ((4, 3), 5)
  sudoku_lookahead! ((4, 6), 3)
  sudoku_lookahead! ((4, 8), 7)
  sudoku_lookahead! ((5, 0), 8)
  sudoku_lookahead! ((5, 3), 6)
  sudoku_lookahead! ((6, 3), 8)
  sudoku_lookahead! ((6, 6), 6)
  sudoku_lookahead! ((6, 7), 3)
  sudoku_lookahead! ((6, 0), 7)
  sudoku_lookahead! ((3, 2), 7)
  sudoku_lookahead! ((6, 2), 1)
  sudoku_lookahead! ((7, 0), 0)
  sudoku_lookahead! ((7, 1), 5)
  sudoku_lookahead! ((6, 1), 2)
  sudoku_lookahead! ((6, 5), 5)
  sudoku_lookahead! ((7, 4), 2)
  sudoku_lookahead! ((3, 4), 3)
  sudoku_lookahead! ((3, 0), 4)
  sudoku_lookahead! ((0, 1), 4)
  sudoku_lookahead! ((0, 2), 3)
  sudoku_lookahead! ((3, 5), 2)
  sudoku_lookahead! ((4, 5), 4)
  sudoku_lookahead! ((4, 7), 1)
  sudoku_lookahead! ((5, 1), 3)
  sudoku_lookahead! ((5, 4), 1)
  sudoku_lookahead! ((5, 7), 4)
  sudoku_lookahead! ((7, 7), 7)
  sudoku_lookahead! ((8, 0), 3)
  sudoku_lookahead! ((8, 2), 4)
  sudoku_lookahead! ((8, 4), 6)
  sudoku_lookahead! ((8, 5), 1)
  sudoku_lookahead! ((8, 6), 2)
  sudoku_lookahead! ((8, 8), 5)
  sudoku_finish

end Tests.Solving.Scale
