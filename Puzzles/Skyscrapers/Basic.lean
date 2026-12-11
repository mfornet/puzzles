module
public import Puzzles.Grid

/-!
# Skyscrapers

Fill an `n × n` grid with buildings of heights `1`–`n` so that

1. every row contains each height exactly once;
2. every column contains each height exactly once;
3. a given height stays in its cell;
4. a clue outside the grid, at the start of a row or a column, is the number of buildings seen
   from there looking along the row or column: a building is seen when it is taller than all the
   buildings before it. A side of a row or column may have no clue.

## Writing a puzzle

`Spec.ofString` reads a picture of `n + 2` lines, with everything at even positions: the grid
with a frame of clues around it. Line `0` holds the clues above the columns (column `c` at
position `2 (c + 1)`), line `n + 1` those below them; line `r + 1` holds row `r`: the clue on its
left at position `0`, its cells at positions `2 (c + 1)` (a digit `1`–`9`, or `.` for an empty
cell) and the clue on its right at position `2 (n + 1)`. A missing clue is a space.

    def spec : Skyscrapers.Spec 3 := .ofString "
      |  2
      |3 . . .
      |  . . . 2
      |  . 3 .
      |  2
    "

## Writing an answer

`grid` reads one line per row, the height in cell `c` at position `2 c` (the clues are not
written):

    grid "
      |1 2 3
      |3 1 2
      |2 3 1
    "
-/

@[expose] public section

namespace Skyscrapers

open Grid (Cell)

/-- The given heights and the clues around an `n × n` grid. -/
structure Spec (n : Nat) where
  /-- The given heights. -/
  given : Cell n n → Option Nat
  /-- The clues above the columns (seen looking down). -/
  top : Fin n → Option Nat
  /-- The clues below the columns (seen looking up). -/
  bottom : Fin n → Option Nat
  /-- The clues left of the rows (seen looking right). -/
  left : Fin n → Option Nat
  /-- The clues right of the rows (seen looking left). -/
  right : Fin n → Option Nat

variable {n : Nat}

/-- The number of buildings seen along `l`, behind a wall of height `h`: those taller than all
the buildings (and the wall) before them. -/
def seenAbove : Nat → List Nat → Nat
  | _, [] => 0
  | h, x :: l => if h < x then seenAbove x l + 1 else seenAbove h l

/-- The number of buildings seen along the heights `l`, from its start. -/
def seen (l : List Nat) : Nat := seenAbove 0 l

/-- The heights of row `r`, from left to right (`f` gives `0`–`n-1` for the heights `1`–`n`). -/
def row (f : Cell n n → Fin n) (r : Fin n) : List Nat :=
  (List.finRange n).map fun c => (f (r, c)).val + 1

/-- The heights of column `c`, from top to bottom. -/
def col (f : Cell n n → Fin n) (c : Fin n) : List Nat :=
  (List.finRange n).map fun r => (f (r, c)).val + 1

/-- The rules of Skyscrapers, for the heights `f` (`0`–`n-1` standing for `1`–`n`). -/
def Valid (s : Spec n) (f : Cell n n → Fin n) : Prop :=
  -- Every row contains each height exactly once.
  (∀ (r v : Fin n), ((List.finRange n).filter fun c => f (r, c) == v).length = 1) ∧
  -- Every column contains each height exactly once.
  (∀ (c v : Fin n), ((List.finRange n).filter fun r => f (r, c) == v).length = 1) ∧
  -- The given heights stay.
  (∀ k m, s.given k = some m → (f k).val + 1 = m) ∧
  -- The clues count the buildings seen: from above, below, the left and the right.
  (∀ c m, s.top c = some m → seen (col f c) = m) ∧
  (∀ c m, s.bottom c = some m → seen (col f c).reverse = m) ∧
  (∀ r m, s.left r = some m → seen (row f r) = m) ∧
  (∀ r m, s.right r = some m → seen (row f r).reverse = m)

instance (s : Spec n) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Skyscrapers puzzle `s`. -/
abbrev puzzle (s : Spec n) : Puzzle where
  Domain := Cell n n
  Image := Fin n
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec n
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec n :=
  let p := Picture.lines s
  { given := fun k => Picture.digit? (Picture.get p (k.1.val + 1) (2 * (k.2.val + 1)))
    top := fun c => Picture.digit? (Picture.get p 0 (2 * (c.val + 1)))
    bottom := fun c => Picture.digit? (Picture.get p (n + 1) (2 * (c.val + 1)))
    left := fun r => Picture.digit? (Picture.get p (r.val + 1) 0)
    right := fun r => Picture.digit? (Picture.get p (r.val + 1) (2 * (n + 1))) }

/-- The height `m` (`1`–`n`) as a value `m - 1` of `Fin n`, taken modulo `n` (the cell `k`
shows that `n > 0`). Kept apart from `grid`, so that its proof does not mention the picture. -/
def ofNumber (k : Cell n n) (m : Nat) : Fin n := ⟨(m - 1) % n, Nat.mod_lt _ k.1.pos⟩

/-- The heights drawn in the picture `s` (see the module doc). The literal builder of answers.
A character that is not a digit reads as `1`, and digits are taken modulo `n` (`0` reads as `n`). -/
def grid (s : String) : Cell n n → Fin n :=
  let p := Picture.lines s
  fun k => ofNumber k ((Picture.digit? (Picture.get p k.1.val (2 * k.2.val))).getD 1)

/-- The heights as a picture (see the module doc). -/
def render (f : Cell n n → Fin n) : String :=
  "\n".intercalate <| (List.finRange n).map fun r =>
    " ".intercalate <| (List.finRange n).map fun c => toString ((f (r, c)).val + 1)

instance (s : Spec n) : Render (puzzle s) := ⟨render⟩

end Skyscrapers
