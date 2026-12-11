module
public import Puzzles.Grid

/-!
# Norinori

A grid is divided into regions. Shade some cells so that

1. every region holds exactly two shaded cells;
2. every shaded cell has exactly one shaded side neighbour.

So the shaded cells form dominoes (two side neighbours), which touch each other only at
corners; a domino may lie across the border of two regions.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a letter
naming the region of the cell (`a`–`z`, then `A`–`Z`). A region is the set of cells with the
same letter; in the challenges every region is side-connected.

    def spec : Norinori.Spec 4 4 := .ofString "
      |a a b b
      |a c c b
      |d c c b
      |d d d b
    "

## Writing an answer

`shading` reads one line per row of cells, with the cells at even positions: `#` for a shaded
cell, anything else (write `.`) for an unshaded one.

    shading "
      |# # . .
      |. . . #
      |. # # #
      |. . . .
    "

(This only shows the format: it is not a solution of the puzzle above.)
-/

@[expose] public section

namespace Norinori

open Grid (Cell)

/-- The regions of a puzzle. -/
structure Spec (rows cols : Nat) where
  /-- The name of the region of a cell: cells with the same name are in the same region. -/
  region : Cell rows cols → Char

variable {rows cols : Nat}

/-- The number of shaded cells in the region of cell `a`. -/
def regionCount (s : Spec rows cols) (f : Cell rows cols → Bool) (a : Cell rows cols) : Nat :=
  (Grid.all rows cols).countP fun b => s.region b == s.region a && f b

/-- Whether the cell at row `i - 1`, column `j - 1` is shaded (`false` off the grid). The
shift by one lets the neighbours of a cell be written without going below `0`. -/
def shadedAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then
    f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- The number of shaded cells among the (up to) 4 side neighbours of cell `a`. -/
def sideShaded (f : Cell rows cols → Bool) (a : Cell rows cols) : Nat :=
  let i := a.1.val; let j := a.2.val
  [shadedAt f i (j + 1), shadedAt f (i + 2) (j + 1), shadedAt f (i + 1) j,
   shadedAt f (i + 1) (j + 2)].count true

/-- The rules of Norinori, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Every region holds exactly two shaded cells (the region of every cell).
  (∀ a, regionCount s f a = 2) ∧
  -- Every shaded cell has exactly one shaded side neighbour.
  (∀ a, f a = true → sideShaded f a = 1)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Norinori puzzle `s`. -/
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
  ⟨fun a => Picture.get p a.1.val (2 * a.2.val)⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def shading (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun a => Picture.get p a.1.val (2 * a.2.val) == '#'

/-- The shading as a picture (see the module doc): `#` for a shaded cell, `.` elsewhere. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Norinori
