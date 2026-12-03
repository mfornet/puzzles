import Challenges

/-!
Reference answers for the challenges, and submissions the checker must reject. Run

    lake env lean Tests/Challenges.lean
-/

open Sudoku

/-! ### Reference answers -/

namespace Tests.S001
open Challenges.Sudoku.S001

def answer : Challenge where
  claim := .unique
    (grid "534678912672195348198342567859761423426853791713924856961537284287419635345286179")
  holds := solvedBy_of_complete (by decide +kernel) (by decide +kernel)

/--
info: Tests.S001.answer: accepted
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

end Tests.S001

namespace Tests.S002
open Challenges.Sudoku.S002

-- The last row has `7` twice: cells (8, 7) and (8, 8). Digit `7` is stored as `6`.
def answer : Challenge where
  claim := .none
  holds := no_solution_of_clash (a := (8, 7)) (b := (8, 8)) (v := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

/--
info: Tests.S002.answer: accepted
no solution
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.S002

namespace Tests.S003
open Challenges.Sudoku.S003

-- The `4` and `5` in rows 7 and 8 can be swapped.
def answer : Challenge where
  claim := .multiple
    (grid "534678912672195348198342567859761423426853791713924856961537284287419635345286179")
    (grid "534678912672195348198342567859761423426853791713924856961437285287519634345286179")
  holds := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/--
info: Tests.S003.answer: accepted
multiple solutions, for example:
534678912
672195348
198342567
859761423
426853791
713924856
961537284
287419635
345286179
and
534678912
672195348
198342567
859761423
426853791
713924856
961437285
287519634
345286179
-/
#guard_msgs in
#check_answer answer : Challenge using Sudoku.grid

end Tests.S003

/-! ### Rejected submissions -/

namespace Tests.Rejected

/-- warning: declaration uses `sorry` -/
#guard_msgs in
def withSorry : Challenges.Sudoku.S003.Challenge := ⟨.none, sorry⟩

/-- error: `Tests.Rejected.withSorry` depends on axioms that are not allowed: [sorryAx] -/
#guard_msgs in
#check_answer withSorry : Challenges.Sudoku.S003.Challenge using Sudoku.grid

-- An answer to a different challenge.
/--
error: `Tests.S001.answer` has type
  Challenges.Sudoku.S001.Challenge
but the challenge is
  Challenges.Sudoku.S002.Challenge
-/
#guard_msgs in
#check_answer Tests.S001.answer : Challenges.Sudoku.S002.Challenge using Sudoku.grid

-- The grid is hidden behind a definition (it could be the output of a solver).
def sol : Cell → Digit :=
  grid "534678912672195348198342567859761423426853791713924856961537284287419635345286179"

def hidden : Challenges.Sudoku.S001.Challenge where
  claim := .unique sol
  holds := Tests.S001.answer.holds

/--
error: every assignment in the claim must be a literal: one of [Sudoku.grid] applied to literals only, but got
  sol
-/
#guard_msgs in
#check_answer hidden : Challenges.Sudoku.S001.Challenge using Sudoku.grid

-- The whole answer is hidden behind a definition.
def indirect : Challenges.Sudoku.S001.Challenge := Tests.S001.answer

/--
error: `Tests.Rejected.indirect` must be written as `{ claim := …, holds := … }`, but its value is
  S001.answer
-/
#guard_msgs in
#check_answer indirect : Challenges.Sudoku.S001.Challenge using Sudoku.grid

end Tests.Rejected
