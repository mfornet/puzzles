module
public import Puzzles.Grid

/-!
# Slant

Draw one diagonal in every cell of the grid, `/` or `\`, so that

1. a number at a grid point (a corner of the cells, the border included) says how many
   diagonals touch that point;
2. the diagonals form no loop.

## How rule 2 is checked

The diagonals cut every cell into two triangles. The diagonals form a loop exactly when some
triangles are shut in by them: walking from triangle to triangle across the sides of the cells
(never across a diagonal), some triangle cannot reach the border of the grid. Indeed a loop
encloses the triangles inside it, and a walk across cell sides never crosses a diagonal, so
cannot leave the loop. Conversely, if a group of triangles cannot reach the border, its outline
is made of diagonals only (a cell side on it would lead to one more triangle of the group, or
lie on the border), and a bounded piece of the plane cut out by segments has a loop of segments
around it. So rule 2 is stated as: the triangles and the outside of the grid (one node) are all
connected (`Graph.connected`, a breadth first search, which the kernel computes quickly).

## Writing a puzzle

`Spec.ofString` reads one line per row of grid points (`rows + 1` lines), with the points at
even positions (`2 j`): a digit `0`–`4`, or `.` for no number.

    def spec : Slant.Spec 3 3 := .ofString "
      |. 1 0 .
      |. . 3 0
      |1 . . .
      |. 1 0 .
    "

## Writing an answer

`diagonals` reads `2 * rows + 1` lines: line `2 i` holds the grid points of row `i` (ignored,
so the numbers can be written there), line `2 i + 1` the cells of row `i`, cell `j` at position
`2 j + 1`. A cell is `╲` or `\` for a diagonal from its top left to its bottom right corner;
anything else (`╱`, `/`) is the other diagonal. In an ordinary Lean string literal, `\` is
written `\\` (it is still one character of the picture); the box-drawing characters `╱` (U+2571)
and `╲` (U+2572) avoid this, and `render` uses them. For the puzzle above:

    diagonals "
      |+ 1 0 +
      | ╲ ╲ ╱
      |+ + 3 0
      | ╱ ╲ ╲
      |1 + + +
      | ╱ ╱ ╲
      |+ 1 0 +
    "
-/

@[expose] public section

namespace Slant

open Grid (Cell)

/-- A grid point `(i, j)`, the top left corner of cell `(i, j)`. -/
abbrev Point (rows cols : Nat) := Fin (rows + 1) × Fin (cols + 1)

/-- The numbers at the grid points. -/
structure Spec (rows cols : Nat) where
  clue : Point rows cols → Option Nat

variable {rows cols : Nat}

/-- The diagonal of the cell at row `i`, column `j`: `some true` for `\`, `some false` for `/`,
`none` off the grid. -/
def diag (f : Cell rows cols → Bool) (i j : Nat) : Option Bool :=
  if h : i < rows ∧ j < cols then some (f (⟨i, h.1⟩, ⟨j, h.2⟩)) else none

/-- The number of diagonals touching grid point `(i, j)`: the `\` of the cells to its top left
and bottom right, the `/` of the cells to its top right and bottom left. -/
def touching (f : Cell rows cols → Bool) (i j : Nat) : Nat :=
  [i > 0 && j > 0 && diag f (i - 1) (j - 1) == some true,
   i > 0 && diag f (i - 1) j == some false,
   j > 0 && diag f i (j - 1) == some false,
   diag f i j == some true].count true

/-! The triangles: node `2 k` is the top triangle of cell number `k` (`Cell.id`, row-major), the
one along the cell's top side, and node `2 k + 1` its bottom triangle, along its bottom side.
With `\` the top triangle also has the cell's right side, with `/` its left side. Node
`2 * rows * cols` is the outside of the grid. -/

/-- The node of the triangle of cell `(i, j)` along its left side. -/
def leftTri (f : Cell rows cols → Bool) (i j : Nat) : Nat :=
  2 * (i * cols + j) + (if diag f i j == some true then 1 else 0)

/-- The node of the triangle of cell `(i, j)` along its right side. -/
def rightTri (f : Cell rows cols → Bool) (i j : Nat) : Nat :=
  2 * (i * cols + j) + (if diag f i j == some true then 0 else 1)

/-- The nodes next to node `n` across a cell side (see above): the outside of the grid is next
to every triangle along the border. -/
def triNbrs (f : Cell rows cols → Bool) (n : Nat) : List Nat :=
  let out := 2 * rows * cols
  if n = out then
    (List.range cols).flatMap (fun j => [2 * j, 2 * ((rows - 1) * cols + j) + 1]) ++
    (List.range rows).flatMap (fun i => [leftTri f i 0, rightTri f i (cols - 1)])
  else
    let k := n / 2
    let i := k / cols
    let j := k % cols
    let back := diag f i j == some true
    -- Across the top or bottom side.
    let vert := if n % 2 = 0 then (if i > 0 then 2 * (k - cols) + 1 else out)
      else (if i + 1 < rows then 2 * (k + cols) else out)
    -- Across the left side (top triangle of `/`, bottom triangle of `\`).
    let toLeft := if j > 0 then rightTri f i (j - 1) else out
    -- Across the right side (top triangle of `\`, bottom triangle of `/`).
    let toRight := if j + 1 < cols then leftTri f i (j + 1) else out
    [vert, if (n % 2 == 0) == back then toRight else toLeft]

/-- The rules of Slant, for the diagonals `f` (`true` is `\`, `false` is `/`). -/
def Valid (s : Spec rows cols) (f : Cell rows cols → Bool) : Prop :=
  -- Every number counts the diagonals touching its grid point.
  (∀ p n, s.clue p = some n → touching f p.1.val p.2.val = n) ∧
  -- No loop: every triangle reaches the outside of the grid across cell sides (module doc).
  Graph.connected (2 * rows * cols + 1) (triNbrs f) (fun _ => true) = true

instance (s : Spec rows cols) : DecidablePred (Valid s) := fun _ => by
  unfold Valid; infer_instance

/-- The Slant puzzle `s`. -/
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
  ⟨fun k => Picture.digit? (Picture.get p k.1.val (2 * k.2.val))⟩

/-- Whether a character of an answer is the diagonal `\` (see the module doc). -/
def isBack (ch : Char) : Bool := ch == '╲' || ch == '\\'

/-- The diagonals drawn in the picture `s` (see the module doc). The literal builder of
answers. -/
def diagonals (s : String) : Cell rows cols → Bool :=
  let p := Picture.lines s
  fun k => isBack (Picture.get p (2 * k.1.val + 1) (2 * k.2.val + 1))

/-- The diagonals as a picture (see the module doc), with `+` at the grid points. -/
def render (f : Cell rows cols → Bool) : String :=
  "\n".intercalate <| (List.range (2 * rows + 1)).map fun l =>
    String.ofList <| (List.range (2 * cols + 1)).map fun x =>
      match l % 2, x % 2 with
      | 0, 0 => '+'
      | 1, 1 => if diag f (l / 2) (x / 2) == some true then '╲' else '╱'
      | _, _ => ' '

instance (s : Spec rows cols) : Render (puzzle s) := ⟨render⟩

end Slant
