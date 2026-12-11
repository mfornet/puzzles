module
public import Puzzles.Grid

/-!
# Kurodoko

Some cells hold numbers. Shade some cells so that

1. a cell with a number is not shaded;
2. a number counts the unshaded cells seen from its cell, its own included: looking up, down,
   left and right, up to the first shaded cell or the edge of the grid;
3. no two shaded cells share a side;
4. the unshaded cells form one group, connected through shared sides.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a number
`1`–`9`, then `a` = 10, `b` = 11, … (`Picture.number?`), or `.` for no number.

    def spec : Kurodoko.Spec 4 4 := .ofString "
      |. 2 5 .
      |. . . .
      |. . . .
      |. . 4 .
    "

## Writing an answer

`shade` reads the same layout: a `#` at a cell's position shades it, anything else (the number,
or `.`) leaves it unshaded. For the puzzle above:

    shade "
      |# 2 5 #
      |. # . .
      |. . . .
      |. # 4 #
    "
-/

@[expose] public section

namespace Kurodoko

open Grid (Cell)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Whether cell `(i, j)` is shaded; off the grid counts as shaded (it stops the view). -/
def shadedAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : i < rows ∧ j < cols then f (⟨i, h.1⟩, ⟨j, h.2⟩) else true

/-- The number of `true`s at the start of a list. -/
def lead : List Bool → Nat
  | [] => 0
  | b :: l => if b then lead l + 1 else 0

/-- The number of unshaded cells seen from cell `k`, its own included: the unshaded cells
next to it in a row, up to the first shaded cell (or the edge), in the four directions. -/
def visible (f : Cell rows cols → Bool) (k : Cell rows cols) : Nat :=
  let i := k.1.val; let j := k.2.val
  1 + lead ((List.range i).map fun t => !shadedAt f (i - 1 - t) j)
    + lead ((List.range rows).map fun t => !shadedAt f (i + 1 + t) j)
    + lead ((List.range j).map fun t => !shadedAt f i (j - 1 - t))
    + lead ((List.range cols).map fun t => !shadedAt f i (j + 1 + t))

/-- The rules of Kurodoko, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- A numbered cell is unshaded, and its number counts the cells it sees.
  (∀ k n, s.clue k = some n → f k = false ∧ visible f k = n) ∧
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

/-- The Kurodoko puzzle `s`. -/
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
  ⟨fun k => Picture.number? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def shade (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The shading as a picture: `#` for a shaded cell, `.` for an unshaded one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Kurodoko
