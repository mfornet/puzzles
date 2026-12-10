import Puzzles

/-!
# Sudoku 008: a medium one

28 clues and one solution. Cells with one digit left are not enough: you also need digits
that have only one place left in a row, column or box.

    . . 5 | . 1 . | 9 . .
    2 . . | . 7 . | 5 . 4
    . . 4 | . . . | . 3 2
    ------+-------+------
    . 1 8 | 6 2 . | . . 7
    . . . | 8 9 . | . 5 .
    . . . | 1 . . | 8 9 6
    ------+-------+------
    . . . | . . 4 | 7 . .
    . 3 . | 2 . . | . 8 .
    . . . | . 6 . | . . .

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S008.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S008

def clues : Sudoku.Clues := .ofString
  "..5.1.9..2...7.5.4..4....32.1862...7...89..5....1..896.....47...3.2...8.....6...."

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S008
