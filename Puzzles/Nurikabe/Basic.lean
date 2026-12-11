module
public import Puzzles.Grid

/-!
# Nurikabe

Some cells hold numbers. Shade some cells so that

1. a cell with a number is not shaded;
2. every island (a group of unshaded cells connected through shared sides, as large as it can
   be) holds exactly one number, and that number is the number of cells of the island;
3. the shaded cells form one group, connected through shared sides;
4. no 2×2 block of cells is all shaded.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a number
`1`–`9`, then `a` = 10, `b` = 11, … (`Picture.number?`), or `.` for no number.

    def spec : Nurikabe.Spec 4 4 := .ofString "
      |2 . . 1
      |. . . .
      |3 . . .
      |. . . .
    "

## Writing an answer

`shade` reads the same layout: a `#` at a cell's position shades it, anything else (the number,
or `.`) leaves it unshaded. For the puzzle above:

    shade "
      |2 . # 1
      |# # # #
      |3 . . #
      |# # # #
    "
-/

@[expose] public section

namespace Nurikabe

open Grid (Cell)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- The island of cell `k` for the shading `f` (`true` is shaded): the numbers (`Cell.id`) of
the unshaded cells connected to `k` through shared sides, found by a breadth first search. -/
def island (f : Cell rows cols → Bool) (k : Cell rows cols) : List Nat :=
  Graph.bfs (Grid.nbrIds rows cols) (fun n => ((Grid.ofId rows cols n).map (!f ·)).getD false)
    (rows * cols + 1) [k.id] [k.id]

/-- The numbers written in the cells of a list of cell numbers. -/
def numbersIn (s : Spec rows cols) (l : List Nat) : List Nat :=
  l.filterMap fun n => (Grid.ofId rows cols n).bind s.clue

/-- The rules of Nurikabe, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- A numbered cell is unshaded.
  (∀ k n, s.clue k = some n → f k = false) ∧
  -- The island of every unshaded cell holds exactly one number, its number of cells.
  (∀ k, f k = false → numbersIn s (island f k) = [(island f k).length]) ∧
  -- The shaded cells are all connected.
  Grid.Connected f ∧
  -- No 2×2 block is all shaded.
  (∀ (r : Fin rows) (c : Fin cols) (hr : r.val + 1 < rows) (hc : c.val + 1 < cols),
    ¬ (f (r, c) = true ∧ f (r, ⟨c.val + 1, hc⟩) = true ∧ f (⟨r.val + 1, hr⟩, c) = true ∧
      f (⟨r.val + 1, hr⟩, ⟨c.val + 1, hc⟩) = true))

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Nurikabe puzzle `s`. -/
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

end Nurikabe
