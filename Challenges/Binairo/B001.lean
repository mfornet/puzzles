import Puzzles

/-!
# Binairo+ 001: a 6×6 easy one

From puzzle-binairo.com (6x6 Easy Binairo+, task `0a11h1j1h01a0|d8a26n3b3b1a1e`). One
solution. `1` is black, `0` white; `=` joins cells of the same color, `x` cells of different
colors (see `Puzzles.Binairo.Basic` for the rules and the picture format).

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Binairo.B001.Challenge using Binairo.grid`.
-/

namespace Challenges.Binairo.B001

def spec : Binairo.Spec 6 6 := .ofString "
  |0 . 1 1 .x.
  |        x
  |.x. . . . .
  |  x
  |1 . . . . .
  |
  |. . . . . 1
  |        =
  |. . . . .=.
  |  =
  |.=. 0 1 . 0
"

abbrev Challenge : Type := Answer (Binairo.puzzle spec)

end Challenges.Binairo.B001
