module
public import Puzzles.Grid

/-!
# Heyawake

The grid is divided into rooms, and some rooms hold a number. Shade some cells so that

1. a room with a number has exactly that many shaded cells;
2. no two shaded cells share a side;
3. the unshaded cells form one group, connected through shared sides;
4. no run of consecutive unshaded cells in a row or a column spans three or more rooms.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells. A cell takes two positions: the cell `(r, c)`
is at position `2 c` of line `r`, holding the letter of its room (any character but a space; a
room is all the cells with the same letter, so two rooms need two letters), followed at position
`2 c + 1` by a digit `0`–`9` when the cell carries the number of its room, or a space. A room's
number is written once, after the letter of one of its cells (here its top left one).

    def spec : Heyawake.Spec 4 4 := .ofString "
      |a0b0c c
      |d b c c
      |e1b f1f
      |e g f f
    "

Here room `a` is the top left cell, with no shaded cell, room `b` the three cells below one
another next to it, with none either, room `c` the two by two square at the top right, without
a number, and so on.

## Writing an answer

`shade` reads one line per row, the cells at even positions: a `#` shades the cell, anything else
(the room letter, or `.`) leaves it unshaded. For the puzzle above:

    shade "
      |a b # c
      |# b c c
      |e b # f
      |# g f f
    "
-/

@[expose] public section

namespace Heyawake

open Grid (Cell)

/-- The rooms and their numbers. -/
structure Spec (rows cols : Nat) where
  /-- The room of a cell: cells with the same letter are in the same room. -/
  room : Cell rows cols → Char
  /-- A number written in a cell: the number of shaded cells of the cell's room. -/
  clue : Cell rows cols → Option Nat

variable {rows cols : Nat}

/-- Whether cell `(i, j)` is shaded; off the grid counts as shaded (it ends a run). -/
def shadedAt (f : Cell rows cols → Bool) (i j : Nat) : Bool :=
  if h : i < rows ∧ j < cols then f (⟨i, h.1⟩, ⟨j, h.2⟩) else true

/-- The room of cell `(i, j)` (a space off the grid). -/
def roomAt (s : Spec rows cols) (i j : Nat) : Char :=
  if h : i < rows ∧ j < cols then s.room (⟨i, h.1⟩, ⟨j, h.2⟩) else ' '

/-- The rooms of the run of unshaded cells starting at cell `k` and going right. -/
def rowRun (s : Spec rows cols) (f : Cell rows cols → Bool) (k : Cell rows cols) : List Char :=
  ((List.range cols).takeWhile fun t => !shadedAt f k.1.val (k.2.val + t)).map
    fun t => roomAt s k.1.val (k.2.val + t)

/-- The rooms of the run of unshaded cells starting at cell `k` and going down. -/
def colRun (s : Spec rows cols) (f : Cell rows cols → Bool) (k : Cell rows cols) : List Char :=
  ((List.range rows).takeWhile fun t => !shadedAt f (k.1.val + t) k.2.val).map
    fun t => roomAt s (k.1.val + t) k.2.val

/-- The number of shaded cells in the room of cell `k`. -/
def shadedInRoom (s : Spec rows cols) (f : Cell rows cols → Bool) (k : Cell rows cols) : Nat :=
  (Grid.all rows cols).countP fun k' => s.room k' == s.room k && f k'

/-- The rules of Heyawake, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- A room with a number has that many shaded cells.
  (∀ k n, s.clue k = some n → shadedInRoom s f k = n) ∧
  -- No two shaded cells side by side in a row …
  (∀ (r : Fin rows) (c : Fin cols) (h : c.val + 1 < cols),
    ¬ (f (r, c) = true ∧ f (r, ⟨c.val + 1, h⟩) = true)) ∧
  -- … nor in a column.
  (∀ (r : Fin rows) (c : Fin cols) (h : r.val + 1 < rows),
    ¬ (f (r, c) = true ∧ f (⟨r.val + 1, h⟩, c) = true)) ∧
  -- The unshaded cells are all connected.
  Grid.Connected (fun k => !f k) ∧
  -- A run of unshaded cells spans at most two rooms (every run is part of the longest run
  -- going right, or down, from its first cell).
  (∀ k, (rowRun s f k).eraseDups.length ≤ 2 ∧ (colRun s f k).eraseDups.length ≤ 2)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Heyawake puzzle `s`. -/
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
   fun k => Picture.digit? (Picture.get p k.1.val (2 * k.2.val + 1))⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def shade (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The shading as a picture: `#` for a shaded cell, `.` for an unshaded one. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Heyawake
