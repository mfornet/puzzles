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

-- def answer : Challenge := by
--   sudoku_start
--   sudoku_lookahead_off! ((6, 6), 7)
--   sudoku_lookahead_off! ((8, 6), 7)
--   sudoku_lookahead! ((6, 7), 7)
--   sudoku_lookahead_off! ((6, 2), 4)
--   sudoku_lookahead_off! ((6, 6), 4)
--   sudoku_lookahead! ((6, 1), 4)
--   sudoku_finish

-- #check_answer answer : Challenge using Sudoku.grid

end Tests.Solving.S005
