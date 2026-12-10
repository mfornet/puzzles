import Puzzles

/-!
# Sudoku 006: a very hard one

Arto Inkala's 2012 puzzle, widely reported as "the world's hardest sudoku": 21 clues and one
solution. Filling in cells with only one digit left gets nowhere here; expect deep lookaheads.

    8 . . | . . . | . . .
    . . 3 | 6 . . | . . .
    . 7 . | . 9 . | 2 . .
    ------+-------+------
    . 5 . | . . 7 | . . .
    . . . | . 4 5 | 7 . .
    . . . | 1 . . | . 3 .
    ------+-------+------
    . . 1 | . . . | . 6 8
    . . 8 | 5 . . | . 1 .
    . 9 . | . . . | 4 . .

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Sudoku.S006.Challenge using Sudoku.grid`.
-/

namespace Challenges.Sudoku.S006

def clues : Sudoku.Clues := .ofString
  "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4.."

abbrev Challenge : Type := Answer (Sudoku.puzzle clues)

end Challenges.Sudoku.S006
