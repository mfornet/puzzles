import Challenges

/-!
Work in progress: the answer to S009 (hard), kept in its own file so that editing it
does not re-check the other solutions. Run

    lake env lean Tests/S009.lean
-/

open Sudoku

namespace Tests.Solving.S009
open Challenges.Sudoku.S009

-- Not solved yet: write the answer here, then uncomment.

-- def answer : Challenge := by
--   sudoku_start
--   …   -- steps such as `sudoku_lookahead! b3 -> 4` (digit 4 in column b, row 3)
--   sudoku_finish

-- #check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S009
