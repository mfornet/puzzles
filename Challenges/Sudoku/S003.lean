import Puzzles

/-!
# Sudoku 003: four cells are missing

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S003.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S003

def clues : Sudoku.Clues := .ofString
  "534678912672195348198342567859761423426853791713924856961.3728.287.1963.345286179"

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S003
