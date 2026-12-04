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
  apply Solving.cells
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
  apply Solving.cells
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
