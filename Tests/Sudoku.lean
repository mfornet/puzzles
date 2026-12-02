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
  "534678912672195348198342567859761423426853791713924856961537284287419635345286.."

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

end Sudoku.Tests
