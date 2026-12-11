module
public import Puzzles.Grid

/-!
# Square Jam

Some cells hold numbers. Divide the grid into pieces so that

1. every piece is a square (a square may hold no number, or several);
2. every number is the side length of the square that holds it;
3. no point of the grid is a corner of four different squares: the walls between the squares
   never cross in a `+`.

## Writing a puzzle

`Spec.ofString` reads one line per row of cells, with the cells at even positions: a number
`1`–`9`, then `a` = 10, `b` = 11, `c` = 12 (`Picture.number?`), or `.` for no number.

    def spec : SquareJam.Spec 4 5 := .ofString "
      |. . . 3 .
      |. . . . .
      |. . . . .
      |. . . . .
    "

## Writing an answer

An answer is the set of walls: for every two cells that share a side, whether a wall separates
them. The pieces are then the groups of cells connected through sides without a wall, and the
walls must agree with them: two cells side by side are in different pieces exactly when a wall
is between them (no wall stops inside a piece).

`walls` reads the walls drawn like the loop of Slitherlink: line `2 r + 1` holds the cells of
row `r`, cell `c` at position `2 c + 1` (ignored, so the numbers can be written there) and the
wall to its right, if any, as a `|` at position `2 c + 2`; line `2 r + 2` holds the walls below
the cells of row `r`, a `-` at position `2 c + 1` under cell `c`. Everything else (the `+`
corners, the border) is ignored. For the puzzle above:

    walls "
      |+-+-+-+-+-+
      ||   |  3  |
      |+ + + + + +
      ||   |     |
      |+-+-+ + + +
      ||   |     |
      |+ + +-+-+-+
      ||   | | | |
      |+-+-+-+-+-+
    "
-/

@[expose] public section

namespace SquareJam

open Grid (Cell)

/-- The places of walls between side neighbours: `.inl (r, c)` separates cell `(r, c)` from cell
`(r, c + 1)`, `.inr (r, c)` separates cell `(r, c)` from cell `(r + 1, c)`. -/
abbrev Wall (rows cols : Nat) := (Fin rows × Fin (cols - 1)) ⊕ (Fin (rows - 1) × Fin cols)

/-- The numbers in the cells. -/
structure Spec (rows cols : Nat) where
  clue : Cell rows cols → Option Nat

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

/-- The bounds `(top, bottom, left, right)` of the cells of the list `l` (by number): the rows
and columns of the smallest rectangle around them. -/
def bounds (l : List Nat) : Nat × Nat × Nat × Nat :=
  let rs := l.map (· / cols); let cs := l.map (· % cols)
  (rs.foldl min (rows * cols), rs.foldl max 0, cs.foldl min (rows * cols), cs.foldl max 0)

/-- The cells of the list `l` (by number) fill a square: as many rows as columns, and as many
cells as the smallest square around them (the cells of a piece are all different). -/
def isSquare (l : List Nat) : Bool :=
  let (r0, r1, c0, c1) := bounds (rows := rows) (cols := cols) l
  r1 + 1 - r0 == c1 + 1 - c0 && l.length == (r1 + 1 - r0) * (c1 + 1 - c0)

/-- The width of the cells of the list `l` (by number): the side of a square. -/
def side (l : List Nat) : Nat :=
  let (_, _, c0, c1) := bounds (rows := rows) (cols := cols) l
  c1 + 1 - c0

/-- The rules of Square Jam, for the walls `f`. -/
def Valid (s : Spec rows cols) (f : Wall rows cols → Bool) : Prop :=
  (∀ k : Cell rows cols, let p := piece f k.id
    -- The walls are those between pieces: no wall separates two cells of a piece.
    (walled f k.id).all (fun n => !p.contains n) = true ∧
    -- Every piece is a square.
    isSquare (rows := rows) (cols := cols) p = true ∧
    -- A number is the side of its square.
    (s.clue k).all (· == side (rows := rows) (cols := cols) p) = true) ∧
  -- No four walls meet at a point: at the top left corner `(r, c)` of cell `(r, c)` (inside the
  -- grid), the four walls are those of the cells above it and to its left.
  (∀ (r : Fin rows) (c : Fin cols), r.val > 0 → c.val > 0 →
    (wallRight f (r.val - 1) (c.val - 1) && wallRight f r.val (c.val - 1) &&
      wallBelow f (r.val - 1) (c.val - 1) && wallBelow f (r.val - 1) c.val) = false)

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The SquareJam puzzle `s`. -/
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
  ⟨fun k => Picture.number? (Picture.get p k.1.val (2 * k.2.val))⟩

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

end SquareJam
