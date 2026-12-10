import Challenges

/-!
Work in progress: the answer to S008 (medium), kept in its own file so that editing it
does not re-check the other solutions. Run

    lake env lean Tests/S008.lean
-/

open Sudoku

namespace Tests.Solving.S008
open Challenges.Sudoku.S008

-- Not solved yet: write the answer here, then uncomment.

def answer : Challenge := by
  sudoku_start
  sudoku_lookahead! i1 -> 8
  sudoku_lookahead! h4 -> 4
  sudoku_lookahead! g4 -> 3
  sudoku_lookahead! f4 -> 5
  sudoku_lookahead! i5 -> 1
  sudoku_lookahead! g5 -> 2
  sudoku_lookahead! a4 -> 9
  sudoku_lookahead! e6 -> 4
  sudoku_lookahead! e8 -> 5
  sudoku_lookahead_off! f1 -> 3
  sudoku_lookahead_off! f2 -> 3
  sudoku_lookahead_off! f8 -> 7
  sudoku_lookahead_off! f9 -> 7
  sudoku_lookahead! e3 -> 8
  sudoku_lookahead! i8 -> 9
  sudoku_lookahead! f8 -> 1
  sudoku_lookahead! e7 -> 3
  sudoku_lookahead! d7 -> 9
  sudoku_lookahead! d9 -> 7
  sudoku_lookahead! f9 -> 8
  sudoku_lookahead! d3 -> 5
  sudoku_lookahead! d2 -> 3
  sudoku_lookahead! d1 -> 4
  sudoku_lookahead! f1 -> 2
  sudoku_lookahead! a1 -> 3
  sudoku_lookahead! i7 -> 5
  sudoku_lookahead! i9 -> 3
  sudoku_lookahead! b2 -> 8
  sudoku_lookahead! a7 -> 8
  sudoku_lookahead! h1 -> 7
  sudoku_lookahead! b1 -> 6
  sudoku_lookahead! b7 -> 2
  sudoku_lookahead! h9 -> 2
  sudoku_lookahead b5 -> 4
  · sudoku_lookahead! b5 -> 7
    sudoku_lookahead! b6 -> 5
    sudoku_contra
  sudoku_lookahead a5 -> 6
  · sudoku_lookahead! a5 -> 7
    sudoku_lookahead! a6 -> 5
    sudoku_contra
  sudoku_lookahead f6 -> 3
  · sudoku_lookahead! f6 -> 7
    sudoku_lookahead! a6 -> 5
    sudoku_contra
  sudoku_lookahead! f5 -> 7
  sudoku_lookahead! c5 -> 3
  sudoku_lookahead! c6 -> 2
  sudoku_lookahead! c8 -> 7
  sudoku_lookahead! c7 -> 6
  sudoku_lookahead! a8 -> 4
  sudoku_lookahead! g9 -> 4
  sudoku_lookahead! g8 -> 6
  sudoku_lookahead! h7 -> 1
  sudoku_lookahead! g3 -> 1
  sudoku_lookahead! h2 -> 6
  sudoku_lookahead! f2 -> 9
  sudoku_lookahead! c2 -> 1
  sudoku_lookahead! a3 -> 7
  sudoku_lookahead! b3 -> 9
  sudoku_lookahead! f3 -> 6
  sudoku_lookahead! c9 -> 9
  sudoku_lookahead! b9 -> 5
  sudoku_lookahead! a9 -> 1
  sudoku_lookahead! a6 -> 5
  sudoku_lookahead! b6 -> 7
  sudoku_finish

#check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S008
