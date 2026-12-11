import Puzzles

/-!
# Binairo+ 002: a 6×6 hard one

From puzzle-binairo.com (6x6 Hard Binairo+, task `l00b0111b10l|1g4k6g1a1e`). One solution.
Few givens: the signs do most of the work.

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Binairo.B002.Challenge using Binairo.grid`.
-/

namespace Challenges.Binairo.B002

def spec : Binairo.Spec 6 6 := .ofString "
  |.=. . . . .
  |
  |. . .=. . .
  |    =
  |0 0 . . 0 1
  |
  |1 1 . . 1 0
  |    x
  |. . . . .=.
  |
  |.=. . . . .
"

abbrev Challenge : Type := Answer (Binairo.puzzle spec)

end Challenges.Binairo.B002
