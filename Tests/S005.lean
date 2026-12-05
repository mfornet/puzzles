import Challenges

/-!
Work in progress: the answer to S005, kept apart from `Tests/Solving.lean` so that editing
it does not re-check the other solutions. Run

    lake env lean Tests/S005.lean
-/

open Sudoku

namespace Tests.Solving.S005
open Challenges.Sudoku.S005

-- Not solved yet: write the answer here, then uncomment.

def answer : Challenge := by
  sudoku_start
  sudoku_lookahead! ((6, 7), 7)
  sudoku_lookahead! ((6, 1), 4)
  sudoku_lookahead! ((7, 1), 7)
  sudoku_lookahead! ((7, 2), 2)
  sudoku_lookahead! ((7, 3), 4)
  sudoku_lookahead! ((6, 6), 5)
  sudoku_lookahead! ((8, 4), 3)
  sudoku_lookahead! ((8, 6), 6)
  sudoku_lookahead! ((6, 2), 3)
  sudoku_lookahead! ((4, 2), 5)
  sudoku_lookahead! ((4, 1), 3)
  sudoku_lookahead! ((0, 6), 4)
  sudoku_lookahead! ((0, 4), 5)
  sudoku_lookahead! ((0, 0), 3)
  sudoku_lookahead! ((0, 8), 6)
  sudoku_lookahead! ((1, 3), 0)
  sudoku_lookahead! ((1, 4), 8)
  sudoku_lookahead! ((4, 3), 7)
  sudoku_lookahead! ((1, 0), 2)
  sudoku_lookahead! ((2, 3), 3)
  sudoku_lookahead! ((2, 5), 4)
  sudoku_lookahead! ((2, 4), 7)
  sudoku_lookahead! ((3, 4), 4)
  sudoku_lookahead! ((5, 3), 5)
  sudoku_lookahead! ((5, 7), 8)
  sudoku_lookahead! ((4, 7), 6)
  sudoku_lookahead! ((3, 8), 5)
  sudoku_lookahead! ((3, 7), 2)
  sudoku_lookahead! ((3, 6), 3)
  sudoku_lookahead! ((3, 5), 8)
  sudoku_lookahead! ((4, 5), 0)
  sudoku_lookahead! ((5, 5), 3)
  sudoku_lookahead! ((5, 6), 0)
  sudoku_lookahead! ((4, 6), 1)
  sudoku_lookahead! ((4, 8), 4)
  sudoku_lookahead! ((4, 0), 8)
  sudoku_lookahead! ((3, 0), 7)
  sudoku_lookahead! ((5, 0), 4)
  sudoku_lookahead! ((2, 7), 5)
  sudoku_lookahead! ((1, 8), 1)
  sudoku_lookahead! ((8, 1), 1)
  sudoku_lookahead! ((2, 8), 8)
  sudoku_lookahead! ((2, 0), 1)
  sudoku_lookahead! ((1, 1), 5)
  sudoku_lookahead! ((8, 0), 5)
  sudoku_finish

#check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S005
