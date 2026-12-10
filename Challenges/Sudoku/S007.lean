import Puzzles

/-!
# Sudoku 007: an easy one

34 clues and one solution. Filling in, again and again, a cell that has only one digit left
solves it.

    . 8 . | . 9 5 | 4 1 .
    . . 1 | 8 . . | . 5 9
    . 9 5 | . . . | . 6 2
    ------+-------+------
    . 7 . | . . 4 | 9 . .
    . . . | . 7 . | . . .
    3 . 9 | 6 . 2 | . . .
    ------+-------+------
    1 . 8 | 4 . . | 7 . 5
    9 6 4 | 7 5 . | . 3 1
    . . . | . 1 . | . . .

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S007.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S007

def clues : Sudoku.Clues := .ofString
  ".8..9541...18...59.95....62.7...49......7....3.96.2...1.84..7.596475..31....1...."

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S007
