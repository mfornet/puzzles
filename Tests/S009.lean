import Challenges

/-!
Work in progress: the answer to S009 (hard), kept in its own file so that editing it
does not re-check the other solutions. Run

    lake env lean Tests/S009.lean
-/

open Sudoku

namespace Tests.Solving.S009
open Challenges.Sudoku.S009

def answer : Challenge := by
  sudoku_start
  sudoku_lookahead! h2 -> 4
  sudoku_lookahead! f6 -> 3
  sudoku_lookahead! c2 -> 9
  sudoku_lookahead! a3 -> 4
  sudoku_lookahead_off d2 -> 7
  · sudoku_lookahead! e2 -> 2
    sudoku_lookahead! f1 -> 8
    sudoku_lookahead! d3 -> 6
    sudoku_lookahead! d6 -> 5
    sudoku_lookahead! f5 -> 4
    sudoku_lookahead! f4 -> 7
    sudoku_lookahead! e4 -> 6
    sudoku_contra
  sudoku_lookahead! e2 -> 7
  sudoku_lookahead! f1 -> 8
  sudoku_lookahead! d2 -> 2
  sudoku_lookahead! d3 -> 6
  sudoku_lookahead! e1 -> 3
  sudoku_lookahead! f5 -> 4
  sudoku_lookahead! f9 -> 9
  sudoku_lookahead! e8 -> 5
  sudoku_lookahead! e7 -> 4
  sudoku_lookahead! d7 -> 3
  sudoku_lookahead! d9 -> 1
  sudoku_lookahead! d8 -> 7
  sudoku_lookahead! d6 -> 5
  sudoku_lookahead! c6 -> 6
  sudoku_lookahead! d5 -> 8
  sudoku_lookahead! d4 -> 9
  sudoku_lookahead! f4 -> 7
  sudoku_lookahead! g2 -> 8
  sudoku_lookahead! i3 -> 1
  sudoku_lookahead! g8 -> 2
  sudoku_lookahead! g1 -> 6
  sudoku_lookahead! i1 -> 9
  sudoku_lookahead! c3 -> 8
  sudoku_lookahead! g7 -> 5
  sudoku_lookahead! b7 -> 8
  sudoku_lookahead! i7 -> 6
  sudoku_lookahead! a7 -> 9
  sudoku_lookahead! a8 -> 1
  sudoku_lookahead! c8 -> 3
  sudoku_lookahead! b9 -> 5
  sudoku_lookahead! a9 -> 6
  sudoku_lookahead! h9 -> 3
  sudoku_lookahead! h8 -> 9
  sudoku_lookahead! i8 -> 8
  sudoku_lookahead! i9 -> 4
  sudoku_lookahead! i4 -> 3
  sudoku_lookahead! g4 -> 1
  sudoku_lookahead! b4 -> 2
  sudoku_lookahead! a5 -> 5
  sudoku_lookahead! a4 -> 8
  sudoku_lookahead! c5 -> 1
  sudoku_lookahead! b5 -> 3
  sudoku_lookahead! e4 -> 6
  sudoku_lookahead! e5 -> 2
  sudoku_lookahead! h5 -> 6
  sudoku_lookahead! h4 -> 5
  sudoku_lookahead! b3 -> 7
  sudoku_lookahead! b1 -> 1
  sudoku_lookahead! a1 -> 2
  sudoku_lookahead! c1 -> 5
  sudoku_lookahead! h1 -> 7
  sudoku_lookahead! h3 -> 2
  sudoku_finish

#check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S009
