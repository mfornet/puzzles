import Puzzles

/-!
# Binairo+ 003: an 8×8 easy one

From puzzle-binairo.com (8x8 Easy Binairo+, task
`b1b0b1f10f1a0d1b1d0a0f01f1b0b1b|2e2j1c1d1a1e6b3d2a1d3d3a2e2a`). One solution.

Submit `def answer : Challenge`, checked with
`#check_answer answer : Challenges.Binairo.B003.Challenge using Binairo.grid`.
-/

namespace Challenges.Binairo.B003

def spec : Binairo.Spec 8 8 := .ofString "
  |.x. 1 . . 0 .x.
  |
  |1 . . . . . . 1
  |
  |0 .=. . . .=. 1
  |
  |. 0 .=. .=. 1 .
  |
  |. 1 . . . . 0 .
  |    x     =
  |0 . .x. .=. . 0
  |
  |1 . . . . . . 1
  |  =         =
  |.x. 0 . . 1 .x.
"

abbrev Challenge : Type := Answer (Binairo.puzzle spec)

end Challenges.Binairo.B003
