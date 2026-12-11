module
public import Puzzles.Grid

/-!
# Kakurasu

Shade some cells of the grid so that

1. the clue right of each row is the sum of the column numbers (from 1, left to right) of the
   shaded cells of that row;
2. the clue below each column is the sum of the row numbers (from 1, top to bottom) of the
   shaded cells of that column.

## Writing a puzzle

Every cell, and every clue, is a field three characters wide: field `k` of a line is at
positions `3 k`, `3 k + 1`, `3 k + 2`, with its character (or the units digit of its number)
at the right, `3 k + 2`, and the tens digit, if any, at `3 k + 1`. Line `r` (for each of the
`rows` rows) holds the cells of row `r` in fields `0 … cols - 1` (write `.`, they are not
read) and the row's clue in field `cols`; the next line holds the column clues, in fields
`0 … cols - 1`. A field without a number is no clue.

    def spec : Kakurasu.Spec 4 4 := .ofString "
      |  .  .  .  .  4
      |  .  .  .  .  5
      |  .  .  .  . 10
      |  .  .  .  .  0
      |  3  5  5  4
    "

## Writing an answer

`shade` reads the cells in the same format: `#` for a shaded cell, anything else (write `.`)
for an unshaded one. The clues may be written too, and are ignored.

    shade "
      |  .  .  .  #  4
      |  .  #  #  .  5
      |  #  #  #  # 10
      |  .  .  .  .  0
      |  3  5  5  4
    "
-/

@[expose] public section

namespace Kakurasu

open Grid (Cell)

/-- The clues: right of each row, and below each column. -/
structure Spec (rows cols : Nat) where
  row : Fin rows → Option Nat
  col : Fin cols → Option Nat

variable {rows cols : Nat}

/-- The sum of the column numbers (from 1) of the shaded cells of row `r`. -/
def rowSum (f : Cell rows cols → Bool) (r : Fin rows) : Nat :=
  ((List.finRange cols).map fun c => if f (r, c) then c.val + 1 else 0).sum

/-- The sum of the row numbers (from 1) of the shaded cells of column `c`. -/
def colSum (f : Cell rows cols → Bool) (c : Fin cols) : Nat :=
  ((List.finRange rows).map fun r => if f (r, c) then r.val + 1 else 0).sum

/-- The rules of Kakurasu, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Each row clue is the sum of the column numbers of the shaded cells of its row.
  (∀ r n, s.row r = some n → rowSum f r = n) ∧
  -- Each column clue is the sum of the row numbers of the shaded cells of its column.
  (∀ c n, s.col c = some n → colSum f c = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Kakurasu puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Bool
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The number in field `k` of line `i` of the picture lines `p` (see the module doc). -/
def field (p : List (List Char)) (i k : Nat) : Option Nat :=
  match Picture.digit? (Picture.get p i (3 * k + 2)) with
  | none => none
  | some u => some (10 * (Picture.digit? (Picture.get p i (3 * k + 1))).getD 0 + u)

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun r => field p r.val cols, fun c => field p rows c.val⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def shade (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (3 * k.2.val + 2) == '#'

/-- The shading as a picture (see the module doc), without the clues. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    String.join <| (List.finRange cols).map fun c => if f (r, c) then "  #" else "  ."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Kakurasu
