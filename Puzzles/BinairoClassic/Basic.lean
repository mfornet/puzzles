module
public import Puzzles.Grid

/-!
# Binairo

Fill every cell of the grid black (`1`) or white (`0`) so that

1. every row and every column has as many black cells as white ones;
2. no three consecutive cells of a row or of a column have the same colour;
3. all rows are different from each other, and all columns are different from each other;
4. the given cells keep their colour.

(This is classic Binairo; `Binairo` is Binairo+, with `=` and `x` signs and no rule 3.)

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: `1` for a
given black cell, `0` for a given white cell, `.` for an empty cell.

    def spec : BinairoClassic.Spec 4 4 := .ofString "
      |1 . . .
      |. . 0 .
      |. 0 . .
      |. . . 1
    "

## Writing an answer

`grid` reads the colouring in the same format: `1` black, anything else (write `0`) white.

    grid "
      |1 0 1 0
      |0 1 0 1
      |1 0 0 1
      |0 1 1 0
    "
-/

@[expose] public section

namespace BinairoClassic

open Grid (Cell)

/-- The given cells: `some true` for black, `some false` for white. -/
structure Spec (rows cols : Nat) where
  given : Cell rows cols → Option Bool

variable {rows cols : Nat}

/-- The number of cells of row `r` with colour `v`. -/
def rowCount (f : Cell rows cols → Bool) (r : Fin rows) (v : Bool) : Nat :=
  (List.finRange cols).countP fun c => f (r, c) == v

/-- The number of cells of column `c` with colour `v`. -/
def colCount (f : Cell rows cols → Bool) (c : Fin cols) (v : Bool) : Nat :=
  (List.finRange rows).countP fun r => f (r, c) == v

/-- The rules of Binairo, for the colouring `f` (`true` is black). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- The given cells keep their colour.
  (∀ k v, s.given k = some v → f k = v) ∧
  -- Every row and every column has as many black cells as white ones.
  (∀ r, rowCount f r true = rowCount f r false) ∧
  (∀ c, colCount f c true = colCount f c false) ∧
  -- No three consecutive cells of a row or of a column have the same colour.
  (∀ (r : Fin rows) (c : Fin cols) (h : c.val + 2 < cols),
    ¬ (f (r, c) = f (r, ⟨c.val + 1, by omega⟩) ∧ f (r, ⟨c.val + 1, by omega⟩) = f (r, ⟨c.val + 2, h⟩))) ∧
  (∀ (r : Fin rows) (c : Fin cols) (h : r.val + 2 < rows),
    ¬ (f (r, c) = f (⟨r.val + 1, by omega⟩, c) ∧ f (⟨r.val + 1, by omega⟩, c) = f (⟨r.val + 2, h⟩, c))) ∧
  -- All rows are different from each other …
  (∀ r r' : Fin rows, r < r' → ∃ c, f (r, c) ≠ f (r', c)) ∧
  -- … and all columns are different from each other.
  (∀ c c' : Fin cols, c < c' → ∃ r, f (r, c) ≠ f (r, c'))

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Binairo puzzle `s`. -/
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
  ⟨fun k => match Picture.get p k.1.val (2 * k.2.val) with
    | '1' => some true
    | '0' => some false
    | _ => none⟩

/-- The colouring drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def grid (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '1'

/-- The colouring as a picture (see the module doc). -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "1" else "0"

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end BinairoClassic
