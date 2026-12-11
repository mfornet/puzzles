module
public import Puzzles.Grid

/-!
# Aquarium

The grid is divided into aquariums (regions of cells). Fill some cells with water so that

1. in each aquarium, the water has one level across its full width, and water falls down: if a
   cell is filled, then every cell of the same aquarium in the same row is filled, and every
   cell of the same aquarium in a lower row (further down the grid) is filled;
2. the number right of a row is the number of filled cells in that row, and the number below a
   column the number of filled cells in that column.

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): each cell is
a letter (`a`–`z`, `A`–`Z`), the name of its aquarium: two cells are in the same aquarium when
they have the same letter. The row's number is at position `2 * cols`, right of the cells. One
more line, below the rows, holds the column numbers at even positions. Numbers are read with
`Picture.number?` (`0`–`9`, then `a` = 10, …); `.` (or nothing) is no number.

    def spec : Aquarium.Spec 3 3 := .ofString "
      |a a b 1
      |a c b 2
      |c c b 3
      |1 2 3
    "

## Writing an answer

`water` reads the cells in the same format: `#` for a filled cell, anything else (write `.`)
for an empty one. The numbers may be written too, and are ignored.

    water "
      |. . # 1
      |. # # 2
      |# # # 3
      |1 2 3
    "
-/

@[expose] public section

namespace Aquarium

open Grid (Cell)

/-- The aquariums and the numbers right of the rows and below the columns. -/
structure Spec (rows cols : Nat) where
  /-- The aquarium of each cell, by its name: cells with the same name are in the same
  aquarium. -/
  region : Cell rows cols → Char
  /-- The number of filled cells in each row, if given. -/
  row : Fin rows → Option Nat
  /-- The number of filled cells in each column, if given. -/
  col : Fin cols → Option Nat

variable {rows cols : Nat}

/-- The number of filled cells in row `r`. -/
def rowWater (f : Cell rows cols → Bool) (r : Fin rows) : Nat :=
  (List.finRange cols).countP fun c => f (r, c)

/-- The number of filled cells in column `c`. -/
def colWater (f : Cell rows cols → Bool) (c : Fin cols) : Nat :=
  (List.finRange rows).countP fun r => f (r, c)

/-- The rules of Aquarium, for the filled cells `f` (`true` is filled). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- One level in each aquarium, and water falls down: if a cell is filled, so is every cell of
  -- its aquarium in the same row or lower.
  (∀ k k', f k = true → s.region k' = s.region k → k.1 ≤ k'.1 → f k' = true) ∧
  -- The numbers count the filled cells of the rows and of the columns.
  (∀ r n, s.row r = some n → rowWater f r = n) ∧
  (∀ c n, s.col c = some n → colWater f c = n)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Aquarium puzzle `s`. -/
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
  ⟨fun k => Picture.get p k.1.val (2 * k.2.val),
   fun r => Picture.number? (Picture.get p r.val (2 * cols)),
   fun c => Picture.number? (Picture.get p rows (2 * c.val))⟩

/-- The filled cells drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def water (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The filled cells as a picture (see the module doc): `#` for a filled cell, `.` for an empty
one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Aquarium
