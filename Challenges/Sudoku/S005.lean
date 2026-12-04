import Puzzles

/-!
# Sudoku 005: an easy one

A real puzzle: 36 clues and one solution, which can be found by filling in, again and again,
a cell that has only one digit left.

    . 9 8 | 2 . 3 | . 1 .
    . . 5 | . . 7 | 8 4 .
    . 7 1 | . . . | 3 . .
    ------+-------+------
    . 1 2 | 7 . . | . . .
    . . . | . 3 . | . . .
    . 3 7 | . 2 . | . . 8
    ------+-------+------
    1 . . | 9 7 2 | . . 3
    7 . . | . 1 6 | 9 2 4
    . . 9 | 3 . 8 | . 5 1

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S005.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S005

def clues : Sudoku.Clues := .ofString
  ".982.3.1...5..784..71...3...127.........3.....37.2...81..972..37...16924..93.8.51"

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S005
