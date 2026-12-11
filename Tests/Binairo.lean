import Challenges

/-!
Binairo+ answers and checks. Run

    lake env lean Tests/Binairo.lean
-/

open Binairo

/-! ### The challenges, solved by lookahead -/

namespace Tests.Binairo.B001
open Challenges.Binairo.B001

-- The goal shows the board: `●` black, `○` white, `·` unknown, with the signs.
/--
trace: ⊢ binairo
        a b c d e f
     1  ○ · ● ● ·x·
                x
     2  ·x· · · · ·
          x
     3  ● · · · · ·
    
     4  · · · · · ●
                =
     5  · · · · ·=·
          =
     6  ·=· ○ ● · ○
-/
#guard_msgs (trace) in
def answer : Challenge := by
  binairo_start
  trace_state
  lookahead! b1 -> 0
  lookahead! e1 -> 0
  lookahead! f1 -> 1
  lookahead! e2 -> 1
  lookahead d2 -> 0
  · lookahead! c2 -> 0
    lookahead! f2 -> 0
    lookahead! d3 -> 0
    lookahead! d4 -> 0
    lookahead! d5 -> 0
    contra
  lookahead c2 -> 1
  · lookahead! b2 -> 1
    lookahead! a2 -> 0
    lookahead! f2 -> 1
    lookahead! b3 -> 0
    lookahead! f3 -> 0
    lookahead! f5 -> 0
    lookahead! e5 -> 0
    lookahead! e4 -> 0
    lookahead! e3 -> 1
    lookahead! d5 -> 1
    lookahead! d3 -> 0
    lookahead! c3 -> 1
    lookahead! d4 -> 0
    contra
  lookahead! c3 -> 0
  lookahead f2 -> 0
  · lookahead! a2 -> 0
    lookahead! b2 -> 0
    contra
  lookahead d3 -> 1
  · lookahead! b3 -> 1
    lookahead! b2 -> 0
    lookahead! a2 -> 1
    lookahead! e3 -> 1
    lookahead! f3 -> 0
    lookahead! a4 -> 0
    lookahead! d4 -> 1
    lookahead! e4 -> 0
    lookahead! d5 -> 0
    lookahead! e5 -> 0
    lookahead! c5 -> 1
    lookahead! c4 -> 0
    lookahead! b4 -> 1
    lookahead! b5 -> 0
    lookahead! a5 -> 1
    lookahead! f5 -> 0
    contra
  lookahead! d4 -> 0
  lookahead! d5 -> 0
  lookahead e3 -> 0
  · lookahead! b3 -> 0
    lookahead! b2 -> 1
    lookahead! a2 -> 0
    lookahead! f3 -> 0
    lookahead! e4 -> 0
    lookahead! c4 -> 1
    lookahead! c5 -> 0
    lookahead! b5 -> 1
    lookahead! e5 -> 0
    contra
  lookahead a2 -> 1
  · lookahead! b2 -> 1
    lookahead! b3 -> 0
    lookahead! f3 -> 1
    lookahead! f5 -> 0
    lookahead! e5 -> 0
    contra
  lookahead! b2 -> 0
  lookahead! b3 -> 1
  lookahead! f3 -> 0
  lookahead! a4 -> 0
  lookahead! f5 -> 1
  lookahead! e5 -> 1
  lookahead! e4 -> 1
  lookahead! e6 -> 0
  lookahead! a6 -> 1
  lookahead! a5 -> 0
  lookahead! b6 -> 1
  lookahead! b5 -> 1
  lookahead! b4 -> 0
  lookahead! c4 -> 1
  lookahead! c5 -> 0
  binairo_finish

/--
info: Tests.Binairo.B001.answer: accepted
unique solution:
001101
101010
110100
001011
010011
110100
-/
#guard_msgs in
#check_answer answer : Challenge using Binairo.grid

end Tests.Binairo.B001

namespace Tests.Binairo.B002
open Challenges.Binairo.B002

def answer : Challenge := by
  binairo_start
  lookahead! c3 -> 1
  lookahead! c2 -> 1
  lookahead! c1 -> 0
  lookahead! d2 -> 1
  lookahead! b2 -> 0
  lookahead! b1 -> 1
  lookahead! a1 -> 1
  lookahead! e2 -> 0
  lookahead! e1 -> 1
  lookahead! d1 -> 0
  lookahead! f1 -> 0
  lookahead! d3 -> 1
  lookahead! c4 -> 0
  lookahead! d4 -> 0
  lookahead! c5 -> 1
  lookahead! c6 -> 0
  lookahead a2 -> 0
  · lookahead! f2 -> 0
    lookahead! a5 -> 0
    lookahead! f5 -> 1
    lookahead! e5 -> 1
    lookahead! b5 -> 0
    lookahead! d5 -> 0
    lookahead! a6 -> 0
    lookahead! b6 -> 0
    contra
  lookahead! f2 -> 1
  lookahead a5 -> 0
  · lookahead! b5 -> 0
    lookahead! a6 -> 0
    lookahead! b6 -> 0
    contra
  lookahead! a6 -> 1
  lookahead! b6 -> 1
  lookahead! b5 -> 0
  lookahead d5 -> 0
  · lookahead! e5 -> 0
    lookahead! f5 -> 0
    contra
  lookahead! e5 -> 1
  lookahead! f5 -> 1
  lookahead! d6 -> 1
  lookahead! e6 -> 0
  lookahead! f6 -> 0
  binairo_finish

/--
info: Tests.Binairo.B002.answer: accepted
unique solution:
110010
001101
001101
110010
001011
110100
-/
#guard_msgs in
#check_answer answer : Challenge using Binairo.grid

end Tests.Binairo.B002

namespace Tests.Binairo.B003
open Challenges.Binairo.B003

def answer : Challenge := by
  binairo_start
  lookahead! h1 -> 0
  lookahead! g1 -> 1
  lookahead! h4 -> 0
  lookahead! h5 -> 1
  lookahead! h8 -> 0
  lookahead! g8 -> 1
  lookahead! g7 -> 1
  lookahead! g2 -> 0
  lookahead! g3 -> 0
  lookahead! f3 -> 0
  lookahead! f2 -> 1
  lookahead! e3 -> 1
  lookahead! g6 -> 0
  lookahead! f6 -> 1
  lookahead! f5 -> 1
  lookahead! f4 -> 0
  lookahead! e4 -> 0
  lookahead! a4 -> 1
  lookahead! c4 -> 1
  lookahead! d4 -> 1
  lookahead! e6 -> 1
  lookahead! d6 -> 0
  lookahead! b6 -> 1
  lookahead! c6 -> 1
  lookahead! c5 -> 0
  lookahead! b7 -> 0
  lookahead! f7 -> 0
  lookahead! b8 -> 0
  lookahead! a8 -> 1
  lookahead! a1 -> 0
  lookahead! b1 -> 1
  lookahead! d1 -> 0
  lookahead! e1 -> 1
  lookahead! e2 -> 0
  lookahead! a5 -> 0
  lookahead! d8 -> 1
  lookahead! e8 -> 0
  lookahead b2 -> 0
  · lookahead! c2 -> 0
    lookahead! d2 -> 0
    contra
  lookahead! b3 -> 1
  lookahead! c3 -> 1
  lookahead! c2 -> 0
  lookahead! d2 -> 1
  lookahead! d3 -> 0
  lookahead! c7 -> 0
  lookahead! d7 -> 1
  lookahead! d5 -> 0
  lookahead! e5 -> 1
  lookahead! e7 -> 0
  binairo_finish

/--
info: Tests.Binairo.B003.answer: accepted
unique solution:
01101010
10010101
01101001
10110010
01001101
01101100
10010011
10010110
-/
#guard_msgs in
#check_answer answer : Challenge using Binairo.grid

end Tests.Binairo.B003

/-! ### Tactics: errors -/

namespace Tests.Binairo.Errors
open Challenges.Binairo.B001

-- a1 is given white: a lookahead making it white finds no contradiction.
/-- error: contra: no contradiction found -/
#guard_msgs in
example : Challenge := by
  binairo_start
  lookahead_off! a1 -> 0

/-- error: expected a cell: column a–f then row 1–6, like `b3` -/
#guard_msgs in
example : Challenge := by
  binairo_start
  lookahead! g1 -> 0

/-- error: expected a color: 1 (black) or 0 (white) -/
#guard_msgs in
example : Challenge := by
  binairo_start
  lookahead! b1 -> 2

/--
error: binairo_finish: the board is not complete yet:
    a b c d e f
 1  ○ ○ ● ● ·x·
            x
 2  ·x· · · · ·
      x
 3  ● · · · · ·

 4  · · · · · ●
            =
 5  · · · · ·=·
      =
 6  ·=· ○ ● · ○
-/
#guard_msgs in
example : Challenge := by
  binairo_start
  lookahead! b1 -> 0
  binairo_finish

-- The same item as a term, set to black (`true`): b1 is not black.
example : Challenge := by
  binairo_start
  lookahead_off (0, 1)
  · contra
  lookahead! e1 -> 0
  lookahead! f1 -> 1
  lookahead! e2 -> 1
  lookahead d2 -> 0
  · lookahead! c2 -> 0
    lookahead! f2 -> 0
    lookahead! d3 -> 0
    lookahead! d4 -> 0
    lookahead! d5 -> 0
    contra
  lookahead c2 -> 1
  · lookahead! b2 -> 1
    lookahead! a2 -> 0
    lookahead! f2 -> 1
    lookahead! b3 -> 0
    lookahead! f3 -> 0
    lookahead! f5 -> 0
    lookahead! e5 -> 0
    lookahead! e4 -> 0
    lookahead! e3 -> 1
    lookahead! d5 -> 1
    lookahead! d3 -> 0
    lookahead! c3 -> 1
    lookahead! d4 -> 0
    contra
  lookahead! c3 -> 0
  lookahead f2 -> 0
  · lookahead! a2 -> 0
    lookahead! b2 -> 0
    contra
  lookahead d3 -> 1
  · lookahead! b3 -> 1
    lookahead! b2 -> 0
    lookahead! a2 -> 1
    lookahead! e3 -> 1
    lookahead! f3 -> 0
    lookahead! a4 -> 0
    lookahead! d4 -> 1
    lookahead! e4 -> 0
    lookahead! d5 -> 0
    lookahead! e5 -> 0
    lookahead! c5 -> 1
    lookahead! c4 -> 0
    lookahead! b4 -> 1
    lookahead! b5 -> 0
    lookahead! a5 -> 1
    lookahead! f5 -> 0
    contra
  lookahead! d4 -> 0
  lookahead! d5 -> 0
  lookahead e3 -> 0
  · lookahead! b3 -> 0
    lookahead! b2 -> 1
    lookahead! a2 -> 0
    lookahead! f3 -> 0
    lookahead! e4 -> 0
    lookahead! c4 -> 1
    lookahead! c5 -> 0
    lookahead! b5 -> 1
    lookahead! e5 -> 0
    contra
  lookahead a2 -> 1
  · lookahead! b2 -> 1
    lookahead! b3 -> 0
    lookahead! f3 -> 1
    lookahead! f5 -> 0
    lookahead! e5 -> 0
    contra
  lookahead! b2 -> 0
  lookahead! b3 -> 1
  lookahead! f3 -> 0
  lookahead! a4 -> 0
  lookahead! f5 -> 1
  lookahead! e5 -> 1
  lookahead! e4 -> 1
  lookahead! e6 -> 0
  lookahead! a6 -> 1
  lookahead! a5 -> 0
  lookahead! b6 -> 1
  lookahead! b5 -> 1
  lookahead! b4 -> 0
  lookahead! c4 -> 1
  lookahead! c5 -> 0
  binairo_finish

end Tests.Binairo.Errors

/-! ### Each contradiction, as a lemma

A 4×4 puzzle, and marks given as numbers: cell `(r, c)` is bit `r * 4 + c`, black if set in the
first number, white if set in the second. -/

namespace Tests.Binairo.Rules

def spec : Spec 4 4 := .ofString "
  |1 1 . .
  |
  |. . .x.
  |=
  |. . . .
  |
  |. . . .
"

-- a1 marked both black and white.
example : Lookahead.Contra (rules spec) 1 1 :=
  Lookahead.Contra.overlap ((0, 0) : Cell 4 4) (by decide +kernel) (by decide +kernel)

-- a1 b1 c1 black.
example : Lookahead.Contra (rules spec) 0b111 0 :=
  Contra.three_row 0 0 (by decide) true (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- a1 a2 a3 white.
example : Lookahead.Contra (rules spec) 0 0b100010001 :=
  Contra.three_col 0 0 (by decide) false (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

-- a1 b1 d1 black: three of four.
example : Lookahead.Contra (rules spec) 0b1011 0 :=
  Contra.row_excess 0 true (by decide +kernel)

-- a1 a2 a4 white.
example : Lookahead.Contra (rules spec) 0 0b1000000010001 :=
  Contra.col_excess 0 false (by decide +kernel)

-- c2 x d2, both black.
example : Lookahead.Contra (rules spec) 0b11000000 0 :=
  Contra.right 1 2 (by decide) false true true (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl

-- a2 = a3, black and white.
example : Lookahead.Contra (rules spec) 0b10000 0b100000000 :=
  Contra.down 1 0 (by decide) true true false (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl

end Tests.Binairo.Rules

/-! ### Other claims -/

namespace Tests.Binairo.Claims

-- `=` between a black and a white given: no solution.
def broken : Spec 4 4 := .ofString "
  |1=0 . .
"

abbrev Broken : Type := Answer (puzzle broken)

def none : Broken := by
  binairo_start_none
  contra

/--
info: Tests.Binairo.Claims.none: accepted
no solution
-/
#guard_msgs in
#check_answer Tests.Binairo.Claims.none : Broken using Binairo.grid

-- An empty 2×2 board: two solutions.
def empty : Spec 2 2 := .ofString ""

abbrev Empty2 : Type := Answer (puzzle empty)

def multiple : Empty2 where
  claim := .multiple (grid "0110") (grid "1001")
  holds := ⟨by decide, by decide +kernel, by decide +kernel⟩

/--
info: Tests.Binairo.Claims.multiple: accepted
multiple solutions, for example:
01
10
and
10
01
-/
#guard_msgs in
#check_answer multiple : Empty2 using Binairo.grid

-- The coloring hidden behind a definition (it could be the output of a solver).
def sol : Cell 2 2 → Bool := grid "0110"

def hidden : Empty2 where
  claim := .multiple sol (grid "1001")
  holds := ⟨by decide, by decide +kernel, by decide +kernel⟩

/--
error: every assignment in the claim must be a literal: one of [Binairo.grid] applied to literals only, but got
  sol
-/
#guard_msgs in
#check_answer hidden : Empty2 using Binairo.grid

end Tests.Binairo.Claims
