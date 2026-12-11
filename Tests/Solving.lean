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

-- The goal shows the board: decided cells as their digit, the empty cell as notes, with `·`
-- for the digits the clues rule out.
/--
trace: ⊢ sudoku
    ···         ┃             ┃
    ·5·  3   4  ┃  6   7   8  ┃  9   1   2
    ···         ┃             ┃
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
#guard_msgs (trace) in
example : Challenge := by
  sudoku_start
  trace_state
  lookahead! a1 -> 5
  sudoku_finish

end Tests.Solving.S004

namespace Tests.Solving.S004
open Challenges.Sudoku.S004

-- The empty cell a1 holds 5: if not, row 1 has no place for a 5.
def solved : Challenge := by
  sudoku_start
  sudoku_lookahead a1 -> 5
  · sudoku_contra
  sudoku_finish

-- The same item as a term, counted from 0.
example : Challenge := by
  sudoku_start
  sudoku_lookahead ((0, 0), 4)
  · sudoku_contra
  sudoku_finish

-- 3 is not in a1: placing it clashes with the 3 in b1.
example : Challenge := by
  sudoku_start
  sudoku_lookahead_off! a1 -> 3
  sudoku_lookahead! a1 -> 5
  sudoku_finish

-- Placing 5 in a1 is no contradiction, so `sudoku_lookahead_off!` fails.
/-- error: contra: no contradiction found -/
#guard_msgs in
example : Challenge := by
  sudoku_start
  sudoku_lookahead_off! a1 -> 5
  sudoku_finish

/-- error: expected a cell: column a–i then row 1–9, like `b3` -/
#guard_msgs in
example : Challenge := by
  sudoku_start
  sudoku_lookahead! j1 -> 5
  sudoku_finish

/-- error: expected a digit 1–9 -/
#guard_msgs in
example : Challenge := by
  sudoku_start
  sudoku_lookahead! a1 -> 0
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

-- Each contradiction rule as a lemma, with a1 ruled out for 5 …
example : Challenge := by
  sudoku_start
  lookahead a1 -> 5
  · exact Contra.row_missing 0 4 (by decide +kernel)
  sudoku_finish

example : Challenge := by
  sudoku_start
  lookahead a1 -> 5
  · exact Contra.col_missing 0 4 (by decide +kernel)
  sudoku_finish

example : Challenge := by
  sudoku_start
  lookahead a1 -> 5
  · exact Contra.box_missing 0 4 (by decide +kernel)
  sudoku_finish

-- … where a1 has no digit left either …
example : Challenge := by
  sudoku_start
  lookahead a1 -> 5
  · exact Contra.no_digit (0, 0) (by decide +kernel)
  sudoku_finish

-- … and with 3 placed in a1, which clashes with the 3 in b1: both are on, and placing marked
-- the 3 of b1 off too.
example : Challenge := by
  sudoku_start
  lookahead_off a1 -> 3
  · exact Contra.peers_clash (0, 0) (0, 1) 2 (by decide) (by decide +kernel) (by decide +kernel)
  lookahead! a1 -> 5
  sudoku_finish

example : Challenge := by
  sudoku_start
  lookahead_off a1 -> 3
  · exact Lookahead.Contra.overlap ((0, 1), 2) (by decide +kernel) (by decide +kernel)
  lookahead! a1 -> 5
  sudoku_finish

-- A lookahead inside a lookahead: with 5 ruled out of a1, 4 is not in a1 either (it clashes
-- with the 4 in c1), and then row 1 has no place for a 5.
def solvedNested : Challenge := by
  sudoku_start
  lookahead a1 -> 5
  · lookahead_off a1 -> 4
    · contra
    contra
  sudoku_finish

-- The game-independent names work as well as the `sudoku_` ones.
example : Challenge := by
  sudoku_start
  lookahead_off! a1 -> 3
  lookahead! a1 -> 5
  sudoku_finish

-- Outside a lookahead goal, the tactics say so.
/--
error: not a lookahead goal of a known game (`Lookahead.Solving R on off G` or `Lookahead.Contra R on off`, with the rules `R` of a game registered with `register_lookahead_game`):
  Challenge
-/
#guard_msgs in
example : Challenge := by
  lookahead! a1 -> 5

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
  sudoku_lookahead! f1 -> 1
  sudoku_lookahead! i1 -> 9
  sudoku_lookahead! a2 -> 3
  sudoku_lookahead! c2 -> 1
  sudoku_lookahead! g2 -> 5
  sudoku_lookahead! i2 -> 4
  sudoku_lookahead! c3 -> 9
  sudoku_lookahead! b3 -> 8
  sudoku_lookahead! e3 -> 5
  sudoku_lookahead! g3 -> 2
  sudoku_lookahead! i4 -> 7
  sudoku_lookahead! b5 -> 1
  sudoku_lookahead! d5 -> 6
  sudoku_lookahead! g5 -> 4
  sudoku_lookahead! i5 -> 8
  sudoku_lookahead! a6 -> 9
  sudoku_lookahead! d6 -> 7
  sudoku_lookahead! d7 -> 9
  sudoku_lookahead! g7 -> 7
  sudoku_lookahead! h7 -> 4
  sudoku_lookahead! a7 -> 8
  sudoku_lookahead! c4 -> 8
  sudoku_lookahead! c7 -> 2
  sudoku_lookahead! a8 -> 1
  sudoku_lookahead! b8 -> 6
  sudoku_lookahead! b7 -> 3
  sudoku_lookahead! f7 -> 6
  sudoku_lookahead! e8 -> 3
  sudoku_lookahead! e4 -> 4
  sudoku_lookahead! a4 -> 5
  sudoku_lookahead! b1 -> 5
  sudoku_lookahead! c1 -> 4
  sudoku_lookahead! f4 -> 3
  sudoku_lookahead! f5 -> 5
  sudoku_lookahead! h5 -> 2
  sudoku_lookahead! b6 -> 4
  sudoku_lookahead! e6 -> 2
  sudoku_lookahead! h6 -> 5
  sudoku_lookahead! h8 -> 8
  sudoku_lookahead! a9 -> 4
  sudoku_lookahead! c9 -> 5
  sudoku_lookahead! e9 -> 7
  sudoku_lookahead! f9 -> 2
  sudoku_lookahead! g9 -> 3
  sudoku_lookahead! i9 -> 6
  sudoku_finish

end Tests.Solving.Scale
