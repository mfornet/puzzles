module
public import Puzzles.Grid

/-!
# Hitori

Every cell of the grid holds a number. Shade some cells so that

1. no number appears twice among the unshaded cells of a row, nor of a column;
2. no two shaded cells share a side;
3. the unshaded cells form one group, connected through shared sides.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a number
`1`–`9`, then `a` = 10, `b` = 11, `c` = 12, … (`Picture.number?`). Every cell must hold a
number (anything else reads as `0`).

    def spec : Hitori.Spec 3 3 := .ofString "
      |1 1 2
      |2 3 1
      |1 2 2
    "

## Writing an answer

`shade` reads the same layout: a `#` at a cell's position shades it, anything else (the number,
or `.`) leaves it unshaded. For the puzzle above:

    shade "
      |# 1 2
      |2 3 1
      |1 2 #
    "
-/

@[expose] public section

namespace Hitori

open Grid (Cell)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  num : Cell rows cols → Nat

variable {rows cols : Nat}

/-- The rules of Hitori, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- No number twice among the unshaded cells of a row …
  (∀ (r : Fin rows) (c c' : Fin cols), c < c' → f (r, c) = false → f (r, c') = false →
    s.num (r, c) ≠ s.num (r, c')) ∧
  -- … nor of a column.
  (∀ (c : Fin cols) (r r' : Fin rows), r < r' → f (r, c) = false → f (r', c) = false →
    s.num (r, c) ≠ s.num (r', c)) ∧
  -- No two shaded cells side by side in a row …
  (∀ (r : Fin rows) (c : Fin cols) (h : c.val + 1 < cols),
    ¬ (f (r, c) = true ∧ f (r, ⟨c.val + 1, h⟩) = true)) ∧
  -- … nor in a column.
  (∀ (r : Fin rows) (c : Fin cols) (h : r.val + 1 < rows),
    ¬ (f (r, c) = true ∧ f (⟨r.val + 1, h⟩, c) = true)) ∧
  -- The unshaded cells are all connected.
  Grid.Connected (fun k => !f k)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Hitori puzzle `s`. -/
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
  ⟨fun k => (Picture.number? (Picture.get p k.1.val (2 * k.2.val))).getD 0⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def shade (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The shading as a picture: `#` for a shaded cell, `.` for an unshaded one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Hitori
