module
public import Puzzles.Grid

/-!
# Nonograms

Shade some cells of the grid so that

1. the clue of each row lists, in order from left to right, the lengths of the runs of
   consecutive shaded cells of that row (an empty clue: no shaded cell in the row);
2. the clue of each column lists, in order from top to bottom, the lengths of the runs of
   consecutive shaded cells of that column (likewise).

## Writing a puzzle

`Spec.ofString` reads the grid with the row clues on its right and the column clues below it.
Lines `0 … rows - 1` hold the rows: the cells at even positions `2 c` (write `.`; they are not
read), then, from position `2 cols + 1` (after two spaces), the row's clue, one number every
two positions. Line `rows` is empty (just `|`). Then the column clues are written downwards:
the clue of column `c` is at position `2 c` of lines `rows + 1`, `rows + 2`, …, one number per
line. A clue ends at the first character that is not a number. Numbers are one character:
`1`–`9`, then `a` = 10, `b` = 11, …, `f` = 15. An empty clue is written `0` (or left out: zeros
are dropped).

    def spec : Nonograms.Spec 4 5 := .ofString "
      |. . . . .  2 1
      |. . . . .  4
      |. . . . .  1 1
      |. . . . .  1
      |
      |3 2 1 3 0
      |  1
    "

Here row 0 has a run of 2 then a run of 1, column 1 a run of 2 then a run of 1, and column 4
no shaded cell.

## Writing an answer

`shade` reads the cells in the same format: `#` for a shaded cell, anything else (write `.`)
for an unshaded one. The clues may be written too, and are ignored.

    shade "
      |# # . # .  2 1
      |# # # # .  4
      |# . . # .  1 1
      |. # . . .  1
      |
      |3 2 1 3 0
      |  1
    "
-/

@[expose] public section

namespace Nonograms

open Grid (Cell)

/-- The clues, as lists of run lengths: of each row, left to right, and of each column, top
to bottom. -/
structure Spec (rows cols : Nat) where
  row : Fin rows → List Nat
  col : Fin cols → List Nat

variable {rows cols : Nat}

/-- The lengths of the runs of `true` of `l`, in order, when a run of length `n` has just been
read (`n = 0`: not in a run). -/
def runsFrom : List Bool → Nat → List Nat
  | [], 0 => []
  | [], n + 1 => [n + 1]
  | true :: l, n => runsFrom l (n + 1)
  | false :: l, 0 => runsFrom l 0
  | false :: l, n + 1 => (n + 1) :: runsFrom l 0

/-- The lengths of the runs of consecutive `true`s of `l`, in order. -/
def runs (l : List Bool) : List Nat := runsFrom l 0

/-- The rules of Nonograms, for the shading `f` (`true` is shaded). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Each row's clue lists the runs of shaded cells of the row, left to right.
  (∀ r, runs ((List.finRange cols).map fun c => f (r, c)) = s.row r) ∧
  -- Each column's clue lists the runs of shaded cells of the column, top to bottom.
  (∀ c, runs ((List.finRange rows).map fun r => f (r, c)) = s.col c)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Nonograms puzzle `s`. -/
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

/-- The numbers `get t`, `get (t + 1)`, … up to the first character that is not a number (at
most `fuel` of them). -/
def readSeq (get : Nat → Char) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, t =>
    match Picture.number? (get t) with
    | none => []
    | some n => n :: readSeq get fuel (t + 1)

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun r => (readSeq (fun t => Picture.get p r.val (2 * cols + 1 + 2 * t)) cols 0).filter
      (· != 0),
    fun c => (readSeq (fun t => Picture.get p (rows + 1 + t) (2 * c.val)) rows 0).filter
      (· != 0)⟩

/-- The shading drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def shade (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => Picture.get p k.1.val (2 * k.2.val) == '#'

/-- The shading as a picture (see the module doc), without the clues. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => if f (r, c) then "#" else "."

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Nonograms
