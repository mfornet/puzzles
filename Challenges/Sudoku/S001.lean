import Puzzles

/-!
# Sudoku 001: every cell is given

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S001.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S001

def clues : Sudoku.Clues := .ofString
  "534678912672195348198342567859761423426853791713924856961537284287419635345286179"

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S001
