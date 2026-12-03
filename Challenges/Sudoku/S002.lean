import Puzzles

/-!
# Sudoku 002: every cell is given, but something is off

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S002.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S002

def clues : Sudoku.Clues := .ofString
  "534678912672195348198342567859761423426853791713924856961537284287419635345286177"

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S002
