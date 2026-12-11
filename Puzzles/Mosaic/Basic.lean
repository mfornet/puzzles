module
public import Puzzles.Grid

/-!
# Mosaic

Shade some cells of a grid so that

1. a number in a cell says how many cells are shaded in the 3×3 block centred on it, the cell
   itself included (fewer cells at the border of the grid). Numbered cells may be shaded or not.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a digit
`0`–`9`, or `.` for no number.

    def spec : Mosaic.Spec 3 3 := .ofString "
      |. 4 .
      |. . 4
      |1 . .
    "

## Writing an answer

`shading` reads one line per row of cells, with the cells at even positions: `#` for a shaded
cell, anything else (`.`) for a cell left blank.

    shading "
      |# # .
      |. # #
      |. . #
    "
-/

@[expose] public section

namespace Mosaic

open Grid (Cell)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Whether the cell at row `i - 1`, column `j - 1` is shaded (`false` off the grid). The
shift by one lets the block around a cell be written without going below `0`. -/
def shadedAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then
    f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- The number of shaded cells in the 3×3 block centred on cell `k`, `k` included. -/
def block (f : Cell rows cols → Bool) (k : Cell rows cols) : Nat :=
  let i := k.1.val; let j := k.2.val
  [shadedAt f i j, shadedAt f i (j + 1), shadedAt f i (j + 2),
   shadedAt f (i + 1) j, shadedAt f (i + 1) (j + 1), shadedAt f (i + 1) (j + 2),
   shadedAt f (i + 2) j, shadedAt f (i + 2) (j + 1), shadedAt f (i + 2) (j + 2)].count true

/-- The rules of Mosaic, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Every number counts the shaded cells of the 3×3 block centred on it.
  ∀ k n, s.clue k = some n → block f k = n

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Mosaic puzzle `s`. -/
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

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => Picture.digit? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def shading (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The shading as a picture (see the module doc). -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Mosaic
