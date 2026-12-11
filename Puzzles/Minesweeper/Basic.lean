module
public import Puzzles.Grid

/-!
# Minesweeper

Place mines in some cells of a grid so that

1. a cell with a number holds no mine;
2. a number says how many of the (up to) 8 cells around it, diagonals included, hold a mine.

Cells without a number may or may not hold a mine.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a digit
`0`–`8`, or `.` for no number.

    def spec : Minesweeper.Spec 3 3 := .ofString "
      |. 2 .
      |2 . .
      |. 1 0
    "

## Writing an answer

`mines` reads one line per row of cells, with the cells at even positions: `*` for a mine,
anything else for no mine (so the numbers can be written too).

    mines "
      |* 2 *
      |2 . .
      |* 1 0
    "
-/

@[expose] public section

namespace Minesweeper

open Grid (Cell)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Whether the cell at row `i - 1`, column `j - 1` holds a mine (`false` off the grid). The
shift by one lets the cells around a cell be written without going below `0`. -/
def mineAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : 0 < i ∧ i - 1 < rows ∧ 0 < j ∧ j - 1 < cols then
    f (⟨i - 1, h.2.1⟩, ⟨j - 1, h.2.2.2⟩)
  else false

/-- The number of mines in the (up to) 8 cells around cell `k`, `k` itself not included. -/
def around (f : Cell rows cols → Bool) (k : Cell rows cols) : Nat :=
  let i := k.1.val; let j := k.2.val
  [mineAt f i j, mineAt f i (j + 1), mineAt f i (j + 2),
   mineAt f (i + 1) j, mineAt f (i + 1) (j + 2),
   mineAt f (i + 2) j, mineAt f (i + 2) (j + 1), mineAt f (i + 2) (j + 2)].count true

/-- The rules of Minesweeper, for the mines `f` (`true` is a mine). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- A cell with a number holds no mine.
  (∀ k n, s.clue k = some n → f k = false) ∧
  -- Every number counts the mines around its cell.
  (∀ k n, s.clue k = some n → around f k = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Minesweeper puzzle `s`. -/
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

/-- The mines drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def mines (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '*'

/-- The mines as a picture (see the module doc). -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "*" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Minesweeper
