module
public import Puzzles.Grid

/-!
# Galaxies

Some points of the grid are marked as centres: a centre is at the centre of a cell, at the
middle of a side between two cells, or at a corner where four cells meet. Divide the grid into
pieces (groups of cells connected through shared sides) so that

1. every piece contains exactly one centre, inside it: the cell or cells the centre touches all
   belong to the piece, and every centre is inside a piece;
2. every piece is symmetric about its centre by a half turn.

## Points

Points are given in doubled coordinates `(y, x)`: the centre of cell `(r, c)` is the point
`(2 r + 1, 2 c + 1)`, the middle of the side between cells `(r, c)` and `(r, c + 1)` is
`(2 r + 1, 2 c + 2)`, that of the side between cells `(r, c)` and `(r + 1, c)` is
`(2 r + 2, 2 c + 1)`, and the corner where cells `(r, c)` and `(r + 1, c + 1)` meet is
`(2 r + 2, 2 c + 2)`. The half turn about a centre `(y, x)` takes the point `(Y, X)` to
`(2 y - Y, 2 x - X)`.

## Writing a puzzle

`Spec.ofString` reads the doubled grid: line `y`, position `x` is the point `(y, x)` (so line
`2 r + 1` holds the cells of row `r` at odd positions). An `o` marks a centre; everything else
(here `.` for the cells, `+` for the corners, and the border) is ignored. Only the points inside
the grid are read (lines `1` to `2 rows - 1`, positions `1` to `2 cols - 1`).

    def spec : Galaxies.Spec 3 3 := .ofString "
      |+-+-+-+
      ||. o .|
      |+ + + +
      ||. . .|
      |+ o +o+
      ||. . .|
      |+-+-+-+
    "

## Writing an answer

An answer is the set of walls: for every two cells that share a side, whether a wall separates
them. The pieces are then the groups of cells connected through sides without a wall, and the
walls must agree with them: two cells side by side are in different pieces exactly when a wall
is between them (no wall stops inside a piece).

`walls` reads the walls drawn on the doubled grid: the wall between cells `(r, c)` and
`(r, c + 1)` is a `|` at position `2 c + 2` of line `2 r + 1`, the wall between cells `(r, c)`
and `(r + 1, c)` a `-` at position `2 c + 1` of line `2 r + 2`. Everything else (the cells, the
`+` corners, the border, the `o` centres) is ignored, so the puzzle can be drawn over. For the
puzzle above:

    walls "
      |+-+-+-+
      ||  o  |
      |+-+-+-+
      ||   | |
      |+ o +o+
      ||   | |
      |+-+-+-+
    "
-/

@[expose] public section

namespace Galaxies

open Grid (Cell)

/-- The places of walls between side neighbours: `.inl (r, c)` separates cell `(r, c)` from cell
`(r, c + 1)`, `.inr (r, c)` separates cell `(r, c)` from cell `(r + 1, c)`. -/
abbrev Wall (rows cols : Nat) := (Fin rows × Fin (cols - 1)) ⊕ (Fin (rows - 1) × Fin cols)

/-- The centres, as points in doubled coordinates `(y, x)` (see the module doc). -/
structure Spec (rows cols : Nat) where
  centres : List (Nat × Nat)

variable {rows cols : Nat}

/-- Whether a wall separates cell `(r, c)` from cell `(r, c + 1)` (`true` off the grid). -/
def wallRight (f : Wall rows cols → Bool) (r c : Nat) : Bool :=
  if h : r < rows ∧ c < cols - 1 then f (.inl (⟨r, h.1⟩, ⟨c, h.2⟩)) else true

/-- Whether a wall separates cell `(r, c)` from cell `(r + 1, c)` (`true` off the grid). -/
def wallBelow (f : Wall rows cols → Bool) (r c : Nat) : Bool :=
  if h : r < rows - 1 ∧ c < cols then f (.inr (⟨r, h.1⟩, ⟨c, h.2⟩)) else true

/-- The cells (by number, `Cell.id`) sharing a side with cell number `n` without a wall
between them. -/
def links (f : Wall rows cols → Bool) (n : Nat) : List Nat :=
  let r := n / cols; let c := n % cols
  (if !wallRight f r c then [n + 1] else []) ++
  (if c > 0 && !wallRight f r (c - 1) then [n - 1] else []) ++
  (if !wallBelow f r c then [n + cols] else []) ++
  (if r > 0 && !wallBelow f (r - 1) c then [n - cols] else [])

/-- The piece of cell number `n`: the numbers of the cells connected to it through sides without
a wall, found by a breadth first search. -/
def piece (f : Wall rows cols → Bool) (n : Nat) : List Nat :=
  Graph.bfs (links (rows := rows) (cols := cols) f) (fun _ => true) (rows * cols + 1) [n] [n]

/-- The cells (by number) sharing a side with cell number `n` with a wall between them. -/
def walled (f : Wall rows cols → Bool) (n : Nat) : List Nat :=
  let r := n / cols; let c := n % cols
  (if c + 1 < cols && wallRight f r c then [n + 1] else []) ++
  (if c > 0 && wallRight f r (c - 1) then [n - 1] else []) ++
  (if r + 1 < rows && wallBelow f r c then [n + cols] else []) ++
  (if r > 0 && wallBelow f (r - 1) c then [n - cols] else [])

/-- The cells (by number) that the point `z` touches: the cell it is the centre of, the two
cells it is between, or the four cells it is the corner of. -/
def cellsAt (z : Nat × Nat) : List Nat :=
  let rs := if z.1 % 2 == 1 then [z.1 / 2] else [z.1 / 2 - 1, z.1 / 2]
  let cs := if z.2 % 2 == 1 then [z.2 / 2] else [z.2 / 2 - 1, z.2 / 2]
  rs.flatMap fun r => cs.map fun c => r * cols + c

/-- The centres inside the piece `p` (a list of cell numbers): those whose cells are all in it. -/
def centresIn (s : Spec rows cols) (p : List Nat) : List (Nat × Nat) :=
  s.centres.filter fun z => (cellsAt (cols := cols) z).all p.contains

/-- The cell (by number) that cell number `n` goes to by the half turn about the point `z`, if
it is in the grid: the point `(Y, X)` of the cell goes to `(2 y - Y, 2 x - X)`. -/
def turn (z : Nat × Nat) (n : Nat) : Option Nat :=
  let Y := 2 * (n / cols) + 1; let X := 2 * (n % cols) + 1
  if Y ≤ 2 * z.1 ∧ 2 * z.1 - Y < 2 * rows ∧ X ≤ 2 * z.2 ∧ 2 * z.2 - X < 2 * cols then
    some ((2 * z.1 - Y) / 2 * cols + (2 * z.2 - X) / 2)
  else none

/-- The rules of Galaxies, for the walls `f`. -/
def Valid (s : Spec rows cols) (f : Wall rows cols → Bool) : Prop :=
  (∀ k : Cell rows cols, let p := piece f k.id
    -- The walls are those between pieces: no wall separates two cells of a piece.
    (walled f k.id).all (fun n => !p.contains n) = true ∧
    -- Every piece contains exactly one centre …
    (centresIn s p).length = 1 ∧
    -- … and is symmetric about it: the half turn takes every cell of it to a cell of it.
    (centresIn s p).all (fun z => (turn (rows := rows) (cols := cols) z k.id).any p.contains)
      = true) ∧
  -- Every centre is inside a piece: the cells it touches are in one piece.
  (∀ z ∈ s.centres, let l := cellsAt (cols := cols) z
    l.all (fun n => (piece f n).contains (l.headD 0)) = true)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Galaxies puzzle `s`. -/
abbrev puzzle (s : Spec rows cols) : Puzzle where
  Domain := Wall rows cols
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
  ⟨(List.range (2 * rows - 1)).flatMap fun y => (List.range (2 * cols - 1)).filterMap fun x =>
    if Picture.get p (y + 1) (x + 1) == 'o' then some (y + 1, x + 1) else none⟩

/-- The walls drawn in the picture `s` (see the module doc). The literal builder of answers. -/
def walls (s : String) : Wall rows cols → Bool :=
  let p := Picture.lines s
  fun
  | .inl (r, c) => Picture.get p (2 * r.val + 1) (2 * c.val + 2) == '|'
  | .inr (r, c) => Picture.get p (2 * r.val + 2) (2 * c.val + 1) == '-'

/-- The walls as a picture (see the module doc), with the border drawn. -/
def render (f : Wall rows cols → Bool) : String :=
  "\n".intercalate <| (List.range (2 * rows + 1)).map fun l =>
    String.ofList <| (List.range (2 * cols + 1)).map fun x =>
      match l % 2, x % 2 with
      | 0, 0 => '+'
      | 0, _ => if l == 0 || wallBelow f (l / 2 - 1) (x / 2) then '-' else ' '
      | _, 0 => if x == 0 || wallRight f (l / 2) (x / 2 - 1) then '|' else ' '
      | _, _ => ' '

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Galaxies
