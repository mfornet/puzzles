import Puzzles

/-!
# Sudoku 009: a hard one

25 clues and one solution. Single digits and single places are not enough: at some point a
digit is confined to one line of a box, or two cells share the same two digits, and ruling
that out takes a lookahead with more than one step.

    . . . | 4 . . | . . .
    3 6 . | . . 1 | . . 5
    . . . | . 9 5 | 3 . .
    ------+-------+------
    . . 4 | . . . | . . .
    . . . | . . . | 9 . 7
    7 9 . | . 1 . | 4 8 2
    ------+-------+------
    . . 7 | . . 2 | . 1 .
    . 4 . | . . 6 | . . .
    . . 2 | . 8 . | 7 . .

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S009.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S009

def clues : Sudoku.Clues := .ofString
  "...4.....36...1..5....953....4............9.779..1.482..7..2.1..4...6.....2.8.7.."

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S009
