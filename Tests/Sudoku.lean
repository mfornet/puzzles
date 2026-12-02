import Puzzles

/-!
Sudoku playground. Open this file in the editor to see the results, or run

    lake env lean Tests/Sudoku.lean

Puzzles are 81 characters in row-major order: `1`-`9` are clues, `.` or `0` is empty.

The search has no pruning yet: with `k` empty cells it checks up to `9^k` complete
grids, so keep `k` small (≤ 4 runs in a few seconds).
-/

namespace Sudoku.Tests

/-- A solved grid, used as the base for the tests below. -/
def solved : String :=
  "534678912672195348198342567859761423426853791713924856961537284287419635345286179"

-- Already complete and valid.
/-- info: "unique solution:\n534678912\n672195348\n198342567\n859761423\n426853791\n713924856\n961537284\n287419635\n345286179" -/
#guard_msgs in
#eval solveString solved

-- Two empty cells at the end.
/-- info: "unique solution:\n534678912\n672195348\n198342567\n859761423\n426853791\n713924856\n961537284\n287419635\n345286179" -/
#guard_msgs in
#eval solveString
  "534678912672195348198342567859761423426853791713924856961537284287419635345286..."

-- Three empty cells spread over different rows and boxes.
/-- info: "unique solution:\n534678912\n672195348\n198342567\n859761423\n426853791\n713924856\n961537284\n287419635\n345286179" -/
#guard_msgs in
#eval solveString
  ".34678912672195348198342567859761423426.53791713924856961537284287419635345286.79"

-- Two clues in the same row clash: no solution.
/-- info: "no solution" -/
#guard_msgs in
#eval solveString
  "534678912672195348198342567859761423426853791713924856961537284287419635345286177"

-- Four cells forming a rectangle over two boxes whose digits can be swapped.
/-- info: "multiple solutions" -/
#guard_msgs in
#eval solveString
  "534678912672195348198342567859761423426853791713924856961.3728.287.1963.345286179"

/-! ### Heuristic only (`refineString`): an outcome, or a refined board with the same solutions -/

-- All clues given: the heuristic completes the board, so the outcome is known.
/-- info: "unique solution:\n534678912\n672195348\n198342567\n859761423\n426853791\n713924856\n961537284\n287419635\n345286179" -/
#guard_msgs in
#eval refineString solved

-- All clues given but they clash: the completed board is invalid.
/-- info: "no solution" -/
#guard_msgs in
#eval refineString
  "534678912672195348198342567859761423426853791713924856961537284287419635345286177"

-- Some cells empty: the heuristic fills the clues and returns the board.
/-- info: "refined board:\n534678912\n672195348\n198342567\n859761423\n426853791\n713924856\n961.3728.\n287.1963.\n345286179" -/
#guard_msgs in
#eval refineString
  "534678912672195348198342567859761423426853791713924856961.3728.287.1963.345286179"

-- Nearly empty: still fast, since no branching happens.
/-- info: "refined board:\n1........\n.........\n.........\n.........\n.........\n.........\n.........\n.........\n........9" -/
#guard_msgs in
#eval refineString
  "1...............................................................................9"

end Sudoku.Tests
