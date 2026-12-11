module
public import Puzzles.Grid

/-!
# Lollipops

A lollipop is a circle (its head) in one cell and a straight line (its stick) in a cell that
shares a side with the head, pointing away from it: a horizontal line if the stick is left or
right of the head, a vertical line if it is above or below. Some circles and lines are given.
Fill in cells with circles and lines (a cell may stay empty) so that

1. every circle and every line is part of a lollipop: one circle and one line;
2. lollipops do not touch: no two parts of different lollipops share a side;
3. two parts of the same type (circle, horizontal line, vertical line) are never next to each
   other along a row or a column: between them (ignoring empty cells) there is a part of
   another type;
4. the given parts are in place.

Rules 1 and 2 together say: every part shares a side with exactly one other part, its partner,
and a circle's partner is a line along the side they share (a horizontal line left or right of
it, a vertical line above or below it), and so is a line's partner a circle. (The stick is one
cell long: a longer stick would put two equal lines next to each other, against rule 3.)

## Writing a puzzle

`Spec.ofString` reads one line per row, with the cells at even positions (`2 c`): `O` a given
circle, `-` a given horizontal line, `|` a given vertical line, `.` (or anything else) nothing
given.

    def spec : Lollipops.Spec 3 3 := .ofString "
      |O . .
      |. . |
      |. . .
    "

## Writing an answer

`parts` reads the answer in the same format, with every part drawn and `.` for an empty cell.

    parts "
      |O - .
      |. . |
      |. . O
    "

Here the parts are coded as `Fin 4`: `0` empty, `1` circle, `2` horizontal line, `3` vertical
line.
-/

@[expose] public section

namespace Lollipops

open Grid (Cell)

/-- What a cell holds: `0` nothing, `1` a circle, `2` a horizontal line, `3` a vertical line. -/
abbrev Part := Fin 4

/-- The given parts. -/
structure Spec (rows cols : Nat) where
  given : Cell rows cols → Option Part

variable {rows cols : Nat}

/-- The part at cell `(i, j)` (`0`, nothing, off the grid). -/
def partAt (f : Cell rows cols → Part) (i j : Nat) : Part :=
  if h : i < rows ∧ j < cols then f (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

/-- The parts left, right, above and below cell `k` (`0` off the grid). -/
def left (f : Cell rows cols → Part) (k : Cell rows cols) : Part :=
  if k.2.val > 0 then partAt f k.1.val (k.2.val - 1) else 0

def right (f : Cell rows cols → Part) (k : Cell rows cols) : Part :=
  partAt f k.1.val (k.2.val + 1)

def up (f : Cell rows cols → Part) (k : Cell rows cols) : Part :=
  if k.1.val > 0 then partAt f (k.1.val - 1) k.2.val else 0

def down (f : Cell rows cols → Part) (k : Cell rows cols) : Part :=
  partAt f (k.1.val + 1) k.2.val

/-- The number of parts sharing a side with cell `k`. -/
def touching (f : Cell rows cols → Part) (k : Cell rows cols) : Nat :=
  [left f k, right f k, up f k, down f k].countP (· ≠ 0)

/-- No two equal parts follow each other in the list, once the empty cells are left out. -/
def separated (l : List Part) : Bool :=
  let ps := l.filter (· ≠ 0)
  (ps.zip ps.tail).all fun (a, b) => a != b

/-- The parts of row `r`, left to right. -/
def rowParts (f : Cell rows cols → Part) (r : Fin rows) : List Part :=
  (List.finRange cols).map fun c => f (r, c)

/-- The parts of column `c`, top to bottom. -/
def colParts (f : Cell rows cols → Part) (c : Fin cols) : List Part :=
  (List.finRange rows).map fun r => f (r, c)

/-- The rules of Lollipops, for the parts `f` (see `Part`). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Part) : Prop :=
  -- Every part belongs to exactly one lollipop, and lollipops do not touch: every part shares a
  -- side with exactly one other part (its partner in the lollipop).
  (∀ k, f k ≠ 0 → touching f k = 1) ∧
  -- A circle's partner is a line along their shared side: a horizontal line left or right of
  -- it, or a vertical line above or below it.
  (∀ k, f k = 1 → left f k = 2 ∨ right f k = 2 ∨ up f k = 3 ∨ down f k = 3) ∧
  -- A horizontal line's partner is a circle left or right of it.
  (∀ k, f k = 2 → left f k = 1 ∨ right f k = 1) ∧
  -- A vertical line's partner is a circle above or below it.
  (∀ k, f k = 3 → up f k = 1 ∨ down f k = 1) ∧
  -- Parts of the same type are separated by a part of another type along rows and columns.
  (∀ r, separated (rowParts f r) = true) ∧
  (∀ c, separated (colParts f c) = true) ∧
  -- The given parts are in place.
  (∀ k p, s.given k = some p → f k = p)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Lollipops puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Cell rows cols
  Image := Part
  domain_finite := inferInstance
  image_finite := inferInstance
  image_decEq := inferInstance
  Instance := Spec rows cols
  inst := s
  is_valid := Valid s
  is_valid_decidable := inferInstance

/-- The part drawn as `ch`, if any (see the module doc). -/
def ofChar? (ch : Char) : Option Part :=
  if ch = 'O' then some 1 else if ch = '-' then some 2 else if ch = '|' then some 3 else none

/-- The character of a part (`.` for nothing). -/
def toChar (p : Part) : Char :=
  if p = 1 then 'O' else if p = 2 then '-' else if p = 3 then '|' else '.'

/-- The spec drawn in the picture `s` (see the module doc). -/
def Spec.ofString (s : String) : Spec rows cols :=
  let p := Picture.lines s
  ⟨fun k => ofChar? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- The parts drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def parts (s : String) : Cell rows cols → Part :=
  let p := Picture.lines s
  fun k => (ofChar? (Picture.get p k.1.val (2 * k.2.val))).getD 0

/-- The parts as a picture (see the module doc). -/
def render (f : Cell rows cols → Part) : String :=
  "\n".intercalate <| (List.finRange rows).map fun r =>
    " ".intercalate <| (List.finRange cols).map fun c => (toChar (f (r, c))).toString

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Lollipops
