import Challenges

/-!
Work in progress: the answer to S005, kept apart from `Tests/Solving.lean` so that editing
it does not re-check the other solutions. Run

    lake env lean Tests/S005.lean
-/

open Sudoku

namespace Tests.Solving.S005
open Challenges.Sudoku.S005

def answer : Challenge := by
  sudoku_start
  sudoku_lookahead! h7 -> 8
  sudoku_lookahead! b7 -> 5
  sudoku_lookahead! b8 -> 8
  sudoku_lookahead! c8 -> 3
  sudoku_lookahead! d8 -> 5
  sudoku_lookahead! g7 -> 6
  sudoku_lookahead! e9 -> 4
  sudoku_lookahead! g9 -> 7
  sudoku_lookahead! c7 -> 4
  sudoku_lookahead! c5 -> 6
  sudoku_lookahead! b5 -> 4
  sudoku_lookahead! g1 -> 5
  sudoku_lookahead! e1 -> 6
  sudoku_lookahead! a1 -> 4
  sudoku_lookahead! i1 -> 7
  sudoku_lookahead! d2 -> 1
  sudoku_lookahead! e2 -> 9
  sudoku_lookahead! d5 -> 8
  sudoku_lookahead! a2 -> 3
  sudoku_lookahead! d3 -> 4
  sudoku_lookahead! f3 -> 5
  sudoku_lookahead! e3 -> 8
  sudoku_lookahead! e4 -> 5
  sudoku_lookahead! d6 -> 6
  sudoku_lookahead! h6 -> 9
  sudoku_lookahead! h5 -> 7
  sudoku_lookahead! i4 -> 6
  sudoku_lookahead! h4 -> 3
  sudoku_lookahead! g4 -> 4
  sudoku_lookahead! f4 -> 9
  sudoku_lookahead! f5 -> 1
  sudoku_lookahead! f6 -> 4
  sudoku_lookahead! g6 -> 1
  sudoku_lookahead! g5 -> 2
  sudoku_lookahead! i5 -> 5
  sudoku_lookahead! a5 -> 9
  sudoku_lookahead! a4 -> 8
  sudoku_lookahead! a6 -> 5
  sudoku_lookahead! h3 -> 6
  sudoku_lookahead! i2 -> 2
  sudoku_lookahead! b9 -> 2
  sudoku_lookahead! i3 -> 9
  sudoku_lookahead! a3 -> 2
  sudoku_lookahead! b2 -> 6
  sudoku_lookahead! a9 -> 6
  sudoku_finish

#check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S005
